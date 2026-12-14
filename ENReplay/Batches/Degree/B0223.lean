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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P059
public import ENReplay.Keys.P063
public import ENReplay.Keys.P069

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-601049) 33554432, #[(⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22593, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove106), (EN.Certificate.SharedKeys.v23362, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v28223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v28245, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove105), (EN.Certificate.SharedKeys.v31091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v30762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38051, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40949, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44334, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-777935) 33554432, #[(⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30886, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32436, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35486, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44220, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40949, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44334, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03509 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-436715) 16777216, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -4), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03510, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13387, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13387, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14595, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13899, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v13899, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove119), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03509 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-653669) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03516, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove17), (EN.Certificate.SharedKeys.v07007, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove108), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14482, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13387, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14595, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-653669) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03509 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-363793) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove26), (EN.Certificate.SharedKeys.v08972, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove114), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove115), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14482, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13899, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-363793) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1299503) 67108864, #[(⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21592, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23327, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23327, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v30974, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23359, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23359, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43775, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v44177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (33513) 33554432, #[(⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove64), (EN.Certificate.SharedKeys.v22027, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23327, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30974, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43678, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44517, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (33513) 33554432, #[(⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-167603) 67108864, #[(⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove81), (EN.Certificate.SharedKeys.v22588, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23359, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30761, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43678, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44308, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44517, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-167603) 67108864, #[(⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-53375) 67108864, #[(⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30890, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43775, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove141), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44308, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44517, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1041485) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14055, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15404, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1200047) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03715, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09405, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14055, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-483909) 33554432, #[(⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove167), (EN.Certificate.SharedKeys.v09471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove168), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15404, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

end EN.Certificate.ReplayDegreeRows.Rows14272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-483909) 33554432, #[(⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove167), (EN.Certificate.SharedKeys.v09471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove168), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15404, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-78569) 4194304, #[(⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12225, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v14332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-179903) 67108864, #[(⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21593, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23370, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23379, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23379, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v43991, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v43991, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44252, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44578, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44057, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44411, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44747, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1295973) 67108864, #[(⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22612, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23370, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35870, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30776, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38622, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44578, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44339, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44411, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44747, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (805713) 67108864, #[(⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (EN.Certificate.SharedKeys.v22641, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23379, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35870, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43991, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41536, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44252, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44578, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44612, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44747, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (805713) 67108864, #[(⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-127155) 8388608, #[(⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23169, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30776, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44057, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44339, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44411, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44612, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44747, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1563463) 67108864, #[(⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38622, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43991, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v43991, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44239, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41536, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44252, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44578, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44057, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44339, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44411, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44612, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44747, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-889255) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03735, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14081, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14081, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v14252, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove238), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15851, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove239), (EN.Certificate.SharedKeys.v15922, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-555879) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03742, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove240), (EN.Certificate.SharedKeys.v09428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11721, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11935, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14081, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15851, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15922, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-555879) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-648537) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03738, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09484, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove241), (EN.Certificate.SharedKeys.v11721, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11721, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11935, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14252, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove238), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14323, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove242), (EN.Certificate.SharedKeys.v15785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove239), (EN.Certificate.SharedKeys.v15922, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-595361) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03734, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12231, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v14323, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove242), (EN.Certificate.SharedKeys.v15785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v14338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15851, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove239), (EN.Certificate.SharedKeys.v15922, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-447933) 67108864, #[(⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21594, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23371, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23371, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23380, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43783, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v43983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44240, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v43992, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44058, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44748, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (76923) 33554432, #[(⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12147, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove243), (EN.Certificate.SharedKeys.v22616, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23371, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28973, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35872, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38628, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44240, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42905, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44340, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44599, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44748, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (76923) 33554432, #[(⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (5743) 8388608, #[(⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22642, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (EN.Certificate.SharedKeys.v23380, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v28973, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v28973, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35872, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30786, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v43992, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42905, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44350, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44748, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-569129) 67108864, #[(⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23170, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30786, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44058, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44340, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44340, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44599, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44350, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44748, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1906781) 67108864, #[(⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12144, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37869, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43783, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38628, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38628, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44240, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v43992, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44241, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42905, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44058, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44340, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44340, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44412, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44599, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44350, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44702, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44748, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-89323) 8388608, #[(⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12154, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21595, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23373, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23382, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23382, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23424, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43777, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43984, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v43993, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v43993, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44253, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44580, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44749, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (397479) 33554432, #[(⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12153, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23373, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35874, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30778, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38625, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43984, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41520, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41520, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42908, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44580, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44341, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44749, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (863023) 67108864, #[(⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12152, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (EN.Certificate.SharedKeys.v22643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23382, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35874, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38646, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43993, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41520, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44253, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42908, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44580, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44749, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (863023) 67108864, #[(⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (72053) 16777216, #[(⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23424, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30778, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44341, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44749, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1194277) 67108864, #[(⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12150, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37855, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43777, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38625, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43984, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38646, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43993, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41520, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38646, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v43993, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41520, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41538, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44253, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42908, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44580, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44341, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44423, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44601, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44703, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44749, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-491879) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03670, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12161, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14062, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v14266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15297, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15341, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-784741) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03682, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09372, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14062, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15297, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-792275) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03677, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove168), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15341, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14159, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-612253) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove241), (EN.Certificate.SharedKeys.v11645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15297, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15341, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-40611) 8388608, #[(⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03669, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12212, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14159, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v14309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v14367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-100913) 33554432, #[(⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12161, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21596, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23374, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23383, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23387, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43987, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v43996, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v43999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44247, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44257, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44584, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44418, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44650, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44432, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44662, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-314957) 67108864, #[(⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12160, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23374, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38612, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43987, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41493, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41501, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44247, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44584, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44418, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44606, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44650, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44608, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-143997) 16777216, #[(⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12159, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23383, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30789, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43996, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41493, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41508, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44257, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44584, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44356, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44606, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44650, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44662, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-251731) 16777216, #[(⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12158, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (EN.Certificate.SharedKeys.v23387, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v28966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v28982, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v43999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41501, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44247, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41508, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44257, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44584, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44432, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44608, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44662, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (26329) 16777216, #[(⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12157, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30789, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44418, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44356, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44606, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44650, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44432, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44608, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44662, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-226971) 33554432, #[(⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43785, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38612, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43987, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43996, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41493, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44246, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v43999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41501, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44247, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41508, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44257, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44584, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44418, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44356, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44606, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44650, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44432, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44608, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44662, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44704, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-957683) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03720, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12167, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14273, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v14273, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15409, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v14349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15880, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-519049) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03727, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09410, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14068, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-844817) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03723, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove167), (EN.Certificate.SharedKeys.v09477, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove168), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14270, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15407, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14273, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15409, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15880, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-844817) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1260239) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03721, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12164, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14270, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v14270, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15407, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14349, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15880, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (63375) 33554432, #[(⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12167, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21597, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23375, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23388, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23388, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23425, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38082, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43786, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v44000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44259, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44585, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44062, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (188239) 33554432, #[(⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12166, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22614, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23375, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30779, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44585, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44345, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-166001) 67108864, #[(⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12165, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (EN.Certificate.SharedKeys.v22645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23388, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30792, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38082, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41537, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44259, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44585, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44619, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-166001) 67108864, #[(⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (242341) 67108864, #[(⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12164, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23425, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30779, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30792, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30792, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38082, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44038, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44062, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44345, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44619, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (33381) 4194304, #[(⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12163, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37868, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43786, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44248, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41537, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44259, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44585, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44038, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44062, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44345, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44430, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44651, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44619, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1645489) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03691, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove249), (EN.Certificate.SharedKeys.v14141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15280, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v14093, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15725, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14373, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove251), (EN.Certificate.SharedKeys.v15594, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15594, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15830, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15563, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

end EN.Certificate.ReplayDegreeRows.Rows14320
end
