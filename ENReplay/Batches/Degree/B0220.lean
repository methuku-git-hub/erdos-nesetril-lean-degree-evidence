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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P043
public import ENReplay.Keys.P058
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1310341) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02416, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v04690, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (EN.Certificate.SharedKeys.v06974, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v06987, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v09462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v06987, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v09462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v09482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12277, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v12512, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13371, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-112129) 33554432, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02412, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove113), (EN.Certificate.SharedKeys.v06974, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v09035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v09035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v12205, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12277, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13066, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (EN.Certificate.SharedKeys.v13371, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14395, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (648263) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02408, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove124), (EN.Certificate.SharedKeys.v05943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove141), (EN.Certificate.SharedKeys.v06987, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v09035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v09063, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (EN.Certificate.SharedKeys.v09482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12205, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12277, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove135), (EN.Certificate.SharedKeys.v13377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v14046, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14395, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (648263) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-493911) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21571, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (EN.Certificate.SharedKeys.v23240, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v23268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v30933, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v23272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (EN.Certificate.SharedKeys.v30935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v23272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v30935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v31010, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v38020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43679, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v43748, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v43833, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v43858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v43971, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (97553) 16777216, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (EN.Certificate.SharedKeys.v23240, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v25115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30933, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v25118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v34770, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v25118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v34770, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v34774, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v43656, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43679, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v23589, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43833, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-146321) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12016, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21966, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (EN.Certificate.SharedKeys.v23268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v25115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30933, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v28103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34770, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34770, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v37862, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43656, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43679, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31640, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (EN.Certificate.SharedKeys.v43858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v44049, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-156247) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12015, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove131), (EN.Certificate.SharedKeys.v21972, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove118), (EN.Certificate.SharedKeys.v23272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (EN.Certificate.SharedKeys.v25118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v28103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34770, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (EN.Certificate.SharedKeys.v31010, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v34774, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v37862, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43656, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43679, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove139), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43971, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44049, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-156247) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-670895) 33554432, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12014, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v23216, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (EN.Certificate.SharedKeys.v43748, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v23589, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43833, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v31640, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (EN.Certificate.SharedKeys.v43858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v31645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove139), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v31645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove142), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43969, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43971, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44049, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-413737) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03466, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v12024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove143), (EN.Certificate.SharedKeys.v13143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v13323, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v13970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v13970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove151), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15610, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351673) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03476, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06912, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove159), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove163), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14210, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14467, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v14555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15610, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-102599) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03472, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06995, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove167), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove169), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14467, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13323, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-61441) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03468, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove171), (EN.Certificate.SharedKeys.v09077, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove172), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v10918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v13444, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (EN.Certificate.SharedKeys.v14210, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14467, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15610, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15780, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-61441) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-394249) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21572, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove175), (EN.Certificate.SharedKeys.v23280, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v23289, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v30939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v23328, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v23328, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v38027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v43756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v43873, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v43882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v44154, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v43930, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v43930, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44319, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44441, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44553, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1654551) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21989, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove207), (EN.Certificate.SharedKeys.v23280, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove211), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v43658, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32437, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43873, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v35487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44154, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44369, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44441, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44498, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44553, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-10845) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v22017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove223), (EN.Certificate.SharedKeys.v23289, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28250, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28250, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove225), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43658, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32463, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44154, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44376, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44498, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44553, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-432285) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove231), (EN.Certificate.SharedKeys.v22599, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove232), (EN.Certificate.SharedKeys.v23328, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v28250, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v30748, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove233), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v37882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43658, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43930, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v44294, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44319, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44369, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44441, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44376, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44498, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44553, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-432285) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-848249) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v30887, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove236), (EN.Certificate.SharedKeys.v43756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v32437, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43873, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v32463, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44154, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43930, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove237), (EN.Certificate.SharedKeys.v43930, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v40923, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v40942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44198, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41522, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44294, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44319, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44369, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44441, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44376, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44498, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44553, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-122201) 33554432, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -4), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v12029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove143), (EN.Certificate.SharedKeys.v13168, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v13168, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14571, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v13976, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove238), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v13976, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove151), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove239), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15492, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15785, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-745003) 67108864, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03488, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove240), (EN.Certificate.SharedKeys.v06931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove159), (EN.Certificate.SharedKeys.v08210, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v11739, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove163), (EN.Certificate.SharedKeys.v11739, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14472, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13168, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v14571, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15785, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-745003) 67108864, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-751521) 33554432, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03484, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove171), (EN.Certificate.SharedKeys.v09084, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove172), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove241), (EN.Certificate.SharedKeys.v11739, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v13450, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14472, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13976, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove238), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15492, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15785, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-751521) 33554432, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-124403) 67108864, #[(⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21573, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove175), (EN.Certificate.SharedKeys.v23281, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v23281, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v30940, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v23329, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v23329, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v31151, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43681, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v43757, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v43874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v43874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v44155, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v43931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v43931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44320, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44554, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-281683) 33554432, #[(⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove242), (EN.Certificate.SharedKeys.v21993, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove207), (EN.Certificate.SharedKeys.v23281, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v25342, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30940, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v35179, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove211), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v35179, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v43659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43681, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v35489, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44155, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v41524, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v41524, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44499, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44554, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-281683) 33554432, #[(⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-271105) 67108864, #[(⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove231), (EN.Certificate.SharedKeys.v22600, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove232), (EN.Certificate.SharedKeys.v23329, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35179, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v30749, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove233), (EN.Certificate.SharedKeys.v31151, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43681, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove243), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41524, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v44295, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44320, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44499, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44554, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-271105) 67108864, #[(⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3999809) 67108864, #[(⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12026, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v30888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove236), (EN.Certificate.SharedKeys.v43757, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v32442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v32442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43874, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35489, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44155, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove243), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41524, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove237), (EN.Certificate.SharedKeys.v43931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v40929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove244), (EN.Certificate.SharedKeys.v44187, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41524, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44295, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44320, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44442, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44499, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44554, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1053) 8388608, #[(⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21574, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove175), (EN.Certificate.SharedKeys.v23283, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v23291, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v30942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v23331, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v23331, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v38029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v43750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v43875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v43883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v44156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v43932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v43932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44321, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44443, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-622685) 33554432, #[(⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21994, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove207), (EN.Certificate.SharedKeys.v23283, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v25345, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove211), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v43660, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32439, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v35491, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44371, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44443, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44500, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-122121) 4194304, #[(⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12033, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v22018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove223), (EN.Certificate.SharedKeys.v23291, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v25345, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove225), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43660, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32453, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35491, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40947, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40947, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44500, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-550259) 67108864, #[(⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove231), (EN.Certificate.SharedKeys.v22601, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove232), (EN.Certificate.SharedKeys.v23331, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v28251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v30750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove233), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v37883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43660, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43682, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v38380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40947, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v44296, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44321, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44371, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44443, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44500, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-550259) 67108864, #[(⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1536169) 33554432, #[(⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v30869, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove236), (EN.Certificate.SharedKeys.v43750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v32439, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v32453, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35491, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v38380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40947, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v38380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove237), (EN.Certificate.SharedKeys.v43932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v40931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44188, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v40947, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41529, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44269, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44296, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44321, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44371, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44443, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44500, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44555, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-398877) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03309, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v12041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove143), (EN.Certificate.SharedKeys.v13149, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v13212, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14545, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v13990, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove245), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v13990, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove151), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove246), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15435, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-63815) 16777216, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03319, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06826, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove159), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove247), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove248), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14410, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13149, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v14545, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove245), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove246), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-76569) 33554432, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06845, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove167), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10774, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10774, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove169), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14084, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14410, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13212, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14545, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-219009) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03311, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove171), (EN.Certificate.SharedKeys.v09043, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove172), (EN.Certificate.SharedKeys.v10753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove247), (EN.Certificate.SharedKeys.v10774, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v13402, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (EN.Certificate.SharedKeys.v14071, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14084, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14410, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13990, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove245), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15435, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15717, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-219009) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3491) 8388608, #[(⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21575, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove175), (EN.Certificate.SharedKeys.v23284, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v23292, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v30943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v23336, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v23336, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v31158, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v43759, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v43878, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v43886, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v44160, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v43938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v43938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44327, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44444, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44450, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44556, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-509913) 67108864, #[(⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12040, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21990, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove207), (EN.Certificate.SharedKeys.v23284, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28202, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28202, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove211), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37877, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v43661, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32420, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43878, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v35476, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44160, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove249), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove250), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44372, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44444, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44501, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44556, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-113181) 16777216, #[(⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v22000, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove223), (EN.Certificate.SharedKeys.v23292, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28217, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28217, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove225), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37885, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43661, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32425, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43886, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35476, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44160, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44378, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44450, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44501, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44556, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-120527) 67108864, #[(⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12038, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove231), (EN.Certificate.SharedKeys.v22602, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove232), (EN.Certificate.SharedKeys.v23336, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v28202, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v28217, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v30755, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove233), (EN.Certificate.SharedKeys.v31158, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v37877, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v37885, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43661, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43683, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove249), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v44302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44327, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44372, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44444, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44378, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44450, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44501, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44556, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-120527) 67108864, #[(⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-152509) 67108864, #[(⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12037, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v30878, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove236), (EN.Certificate.SharedKeys.v43759, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v32420, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43878, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v32425, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43886, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35476, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44160, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove249), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove237), (EN.Certificate.SharedKeys.v43938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v40914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove250), (EN.Certificate.SharedKeys.v44193, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v40917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41494, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44327, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44372, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44444, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44378, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44450, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44501, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44556, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-284331) 16777216, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03374, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v12048, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove143), (EN.Certificate.SharedKeys.v13156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v13336, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14560, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove251), (EN.Certificate.SharedKeys.v13858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15052, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v13997, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove151), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v15078, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-322397) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03388, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06870, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove159), (EN.Certificate.SharedKeys.v08170, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10801, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove163), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v14560, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove251), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-404323) 33554432, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03383, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06981, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove167), (EN.Certificate.SharedKeys.v08170, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10885, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10899, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove169), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14255, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13336, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14560, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove251), (EN.Certificate.SharedKeys.v15052, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15078, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1217575) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03379, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v08951, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove172), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v10885, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v13427, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14255, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15052, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-731059) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03376, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v09057, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove253), (EN.Certificate.SharedKeys.v10801, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove163), (EN.Certificate.SharedKeys.v10899, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove169), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v13427, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14255, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13997, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove151), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (EN.Certificate.SharedKeys.v15078, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15750, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-795901) 33554432, #[(⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12048, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21576, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove175), (EN.Certificate.SharedKeys.v23285, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v23295, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v30944, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v23332, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v31036, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v23337, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v31039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v43760, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v43879, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v43888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v44161, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v43935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v44192, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v44205, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v44271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v43939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v44194, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v44207, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v44272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44325, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44445, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44452, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44557, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (51731) 67108864, #[(⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12047, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v21991, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove207), (EN.Certificate.SharedKeys.v23285, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (EN.Certificate.SharedKeys.v25340, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30944, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove211), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32429, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43879, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v35481, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44161, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44192, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v41502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44194, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v41523, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44445, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44557, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-164939) 16777216, #[(⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12046, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v22019, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove223), (EN.Certificate.SharedKeys.v23295, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (EN.Certificate.SharedKeys.v25340, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove208), (EN.Certificate.SharedKeys.v30944, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (EN.Certificate.SharedKeys.v28238, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31036, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v28252, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove225), (EN.Certificate.SharedKeys.v31039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v37888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v32461, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35481, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44161, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v40939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44205, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v40943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44207, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41523, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44452, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44557, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (233461) 67108864, #[(⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12045, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v22582, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove232), (EN.Certificate.SharedKeys.v23332, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove209), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (EN.Certificate.SharedKeys.v28238, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove224), (EN.Certificate.SharedKeys.v31036, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove210), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (EN.Certificate.SharedKeys.v30752, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove233), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v37888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v38360, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44192, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44205, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v44300, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44325, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44445, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44452, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44557, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-772355) 33554432, #[(⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12044, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v22603, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove254), (EN.Certificate.SharedKeys.v23337, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (EN.Certificate.SharedKeys.v28203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove211), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (EN.Certificate.SharedKeys.v28252, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove225), (EN.Certificate.SharedKeys.v31039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove212), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (EN.Certificate.SharedKeys.v30752, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove233), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove213), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (EN.Certificate.SharedKeys.v37888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove226), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove214), (EN.Certificate.SharedKeys.v43684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove237), (EN.Certificate.SharedKeys.v43939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v40925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44194, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v40943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44207, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41523, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44300, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44325, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44445, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44452, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44557, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-9873) 16777216, #[(⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12043, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (EN.Certificate.SharedKeys.v30882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove236), (EN.Certificate.SharedKeys.v43760, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (EN.Certificate.SharedKeys.v32429, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove215), (EN.Certificate.SharedKeys.v43879, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (EN.Certificate.SharedKeys.v32461, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove227), (EN.Certificate.SharedKeys.v43888, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (EN.Certificate.SharedKeys.v35481, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove216), (EN.Certificate.SharedKeys.v44161, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (EN.Certificate.SharedKeys.v38360, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove234), (EN.Certificate.SharedKeys.v43935, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (EN.Certificate.SharedKeys.v40913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove217), (EN.Certificate.SharedKeys.v44192, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (EN.Certificate.SharedKeys.v40939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove228), (EN.Certificate.SharedKeys.v44205, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (EN.Certificate.SharedKeys.v41502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove218), (EN.Certificate.SharedKeys.v44271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove237), (EN.Certificate.SharedKeys.v43939, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (EN.Certificate.SharedKeys.v40925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove219), (EN.Certificate.SharedKeys.v44194, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (EN.Certificate.SharedKeys.v40943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove229), (EN.Certificate.SharedKeys.v44207, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (EN.Certificate.SharedKeys.v41523, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove220), (EN.Certificate.SharedKeys.v44272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (EN.Certificate.SharedKeys.v44300, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove235), (EN.Certificate.SharedKeys.v44325, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (EN.Certificate.SharedKeys.v44373, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove221), (EN.Certificate.SharedKeys.v44445, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (EN.Certificate.SharedKeys.v44380, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove230), (EN.Certificate.SharedKeys.v44452, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (EN.Certificate.SharedKeys.v44502, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove222), (EN.Certificate.SharedKeys.v44557, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1675413) 33554432, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03424, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v12055, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove255), (EN.Certificate.SharedKeys.v13258, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v13181, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14575, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove251), (EN.Certificate.SharedKeys.v13865, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14937, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v14977, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove238), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v14004, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove256), (EN.Certificate.SharedKeys.v15028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove246), (EN.Certificate.SharedKeys.v15005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove239), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15475, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1482539) 16777216, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03433, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove167), (EN.Certificate.SharedKeys.v08186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10839, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove241), (EN.Certificate.SharedKeys.v11668, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10860, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove257), (EN.Certificate.SharedKeys.v11712, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14216, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13181, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (EN.Certificate.SharedKeys.v14575, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove251), (EN.Certificate.SharedKeys.v14977, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove238), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove239), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334485) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03438, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v06898, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove159), (EN.Certificate.SharedKeys.v08186, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (EN.Certificate.SharedKeys.v10789, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v11668, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v10819, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove248), (EN.Certificate.SharedKeys.v11712, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (EN.Certificate.SharedKeys.v14144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13258, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (EN.Certificate.SharedKeys.v14575, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove251), (EN.Certificate.SharedKeys.v14937, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove246), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove252), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-460577) 16777216, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03429, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v08965, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove172), (EN.Certificate.SharedKeys.v10789, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (EN.Certificate.SharedKeys.v10839, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove241), (EN.Certificate.SharedKeys.v11668, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (EN.Certificate.SharedKeys.v13437, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (EN.Certificate.SharedKeys.v14144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (EN.Certificate.SharedKeys.v14216, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (EN.Certificate.SharedKeys.v14448, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (EN.Certificate.SharedKeys.v13865, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (EN.Certificate.SharedKeys.v14937, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (EN.Certificate.SharedKeys.v14977, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove238), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (EN.Certificate.SharedKeys.v15475, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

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

end EN.Certificate.ReplayDegreeRows.Rows14128
end
