module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayMin.Minimum7
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00107 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-441627) 33554432, #[(⟨3, 7, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00108, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00392, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00573, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00649, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00715, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00107 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (72875) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00109, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00381, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00572, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00649, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00715, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-195) 2097152, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00382, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01140, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01513, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02100, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02338, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02606, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02896, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03206, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03452, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (157147) 67108864, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00392, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00935, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01513, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01587, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02338, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02471, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02896, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03005, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03452, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-110803) 67108864, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00381, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01210, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01587, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02100, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02338, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02740, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03005, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03206, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03452, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-559561) 33554432, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00380, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02000, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02471, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02606, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02896, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02740, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03005, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03206, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03452, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (70467) 4194304, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00326, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00902, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01480, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01481, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02306, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02458, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02856, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02859, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03369, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (856399) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00322, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01139, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01481, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02063, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02306, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02605, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02859, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03123, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03369, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7953257) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00323, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01138, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01480, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02063, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02306, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02602, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02856, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03123, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03369, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1025839) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00321, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01984, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02458, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02602, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02856, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02605, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02859, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03123, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03369, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-157493) 67108864, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01140, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03978, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04265, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05226, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05894, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06423, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08356, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08927, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06098, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06450, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08689, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08947, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09637, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10239, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10633, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10882, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-232573) 33554432, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01139, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03990, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04265, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05246, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05894, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06080, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06423, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08669, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08927, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05530, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06450, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08369, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08947, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09650, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10239, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10646, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10882, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-915065) 16777216, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01138, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04913, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05226, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05246, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05894, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08238, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08356, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08669, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08927, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08251, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08689, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08369, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08947, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10364, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10633, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10646, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10882, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-397065) 33554432, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01137, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05079, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06080, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06423, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08238, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08356, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08669, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08927, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09526, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09637, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09650, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10239, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10364, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10633, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10646, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10882, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6569) 4194304, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01136, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05105, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06098, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05530, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06450, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08251, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08689, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08369, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08947, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09526, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09637, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09650, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10239, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10364, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10633, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10646, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10882, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-825745) 67108864, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00902, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03841, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04135, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04136, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04650, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04865, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05707, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04865, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05707, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07333, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07919, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07920, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08165, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2262031) 67108864, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00898, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03977, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04136, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04569, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04650, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05509, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06665, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05509, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06665, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07720, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07920, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08075, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08165, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-11117) 524288, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00899, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03976, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04135, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04569, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04650, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05506, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05707, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06665, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05506, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05707, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06665, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07719, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07919, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08075, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08165, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-617895) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00897, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04792, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04865, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05506, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05707, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05509, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06665, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06865, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07223, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07333, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07719, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07919, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07720, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07920, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08075, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08165, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-617895) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-866973) 67108864, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03978, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15976, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16047, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16305, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16486, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16581, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17700, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17825, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16746, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18157, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18255, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16746, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18157, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18255, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19409, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19472, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20073, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20392, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20175, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20442, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20535, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20641, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-126729) 67108864, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03977, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16023, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16047, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16438, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16486, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16528, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16581, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17787, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17825, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16914, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18468, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18635, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16914, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18468, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18635, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18991, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19472, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20363, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20392, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20415, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20442, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20583, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20641, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-71453) 16777216, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03976, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16231, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16305, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16438, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16486, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17680, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17700, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17787, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17825, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18084, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18157, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18468, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19099, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18084, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18157, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18468, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19099, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20034, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20073, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20363, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20392, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20487, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20535, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20583, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20641, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (278823) 16777216, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03975, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16283, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16528, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16581, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17680, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17700, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17787, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17825, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18218, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18255, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18635, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19099, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18218, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18255, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18635, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19099, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20136, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20175, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20415, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20442, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20487, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20535, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20583, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20641, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (859599) 33554432, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03974, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16696, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16746, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16914, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18084, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18157, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18468, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18559, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18218, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18255, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18635, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19099, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19606, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19672, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18942, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19409, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18991, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19472, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20034, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20073, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20363, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20392, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20136, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20175, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20415, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20442, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20487, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20535, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20583, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20641, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (859599) 33554432, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (48473) 67108864, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00361, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00923, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01497, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01575, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02322, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02447, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02838, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02955, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03390, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1124779) 33554432, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00357, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01160, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01497, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02084, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02322, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02584, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02838, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03144, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03390, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-655967) 16777216, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00356, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01201, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01575, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02084, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02322, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02657, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02955, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03144, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03390, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-202753) 33554432, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00355, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01877, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02447, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02584, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02838, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02657, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02955, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03144, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03390, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-252579) 33554432, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01161, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03985, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04271, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05240, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05900, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05517, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06430, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08934, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06092, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06443, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08696, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08954, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09630, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10232, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10640, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10889, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (744065) 67108864, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01160, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03996, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04271, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05900, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06086, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06430, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08676, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08934, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05523, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06443, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08376, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08954, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09643, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10232, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10653, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10889, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-668709) 33554432, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01159, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04920, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05240, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05900, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08676, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08934, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08258, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08696, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08376, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08954, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10371, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10640, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10653, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10889, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (848527) 67108864, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01158, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05086, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05517, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06086, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06430, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08676, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08934, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09519, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09630, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09643, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10232, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10371, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10640, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10653, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10889, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (992045) 33554432, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01157, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05091, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06092, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05523, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06443, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08258, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08696, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08376, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08954, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09519, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09630, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09643, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10232, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10371, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10640, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10653, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10889, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-689879) 33554432, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00923, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03847, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04142, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04656, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04861, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05703, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05749, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06872, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04872, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05755, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06879, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07340, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07927, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07958, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08172, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-789065) 67108864, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00918, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03984, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04142, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04576, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04656, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05502, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05703, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06672, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06872, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05516, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06679, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06879, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07727, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07927, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08082, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08172, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (234777) 67108864, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00917, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04008, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04576, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04656, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05548, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05749, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06672, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06872, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05590, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05755, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06679, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06879, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07758, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07958, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08082, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08172, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-952031) 33554432, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00916, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04761, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04861, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05502, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05703, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05548, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05749, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06672, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06872, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07230, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07340, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07727, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07927, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07758, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07958, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08082, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08172, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-719251) 67108864, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00915, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04799, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04872, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05516, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05590, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05755, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06679, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06879, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07230, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07340, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07727, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07927, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07758, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07958, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08082, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08172, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-377965) 67108864, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03985, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15977, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16048, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16487, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16582, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17826, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16745, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16971, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18158, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18560, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18254, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18680, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19155, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19673, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16747, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18159, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18561, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18256, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18682, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19156, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19674, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19408, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19471, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20074, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20393, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20176, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20443, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20536, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20642, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (105) 4096, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03984, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16024, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16048, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16487, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16529, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16582, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17788, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17826, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16913, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16971, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18469, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18560, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18634, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18680, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19607, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19673, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16915, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18470, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18561, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18636, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18682, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19608, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19674, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18990, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19471, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20364, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20393, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20416, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20443, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20584, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20642, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-425581) 67108864, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03983, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16232, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16487, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17788, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17826, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18085, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18158, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18469, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18560, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19100, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19155, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19607, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19673, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18086, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18159, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18470, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18561, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19101, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19156, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19608, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19674, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20035, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20074, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20364, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20393, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20488, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20536, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20584, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20642, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1413965) 67108864, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03982, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16284, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16529, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16582, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17788, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17826, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18217, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18254, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18634, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18680, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19100, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19155, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19607, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19673, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18219, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18256, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18636, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18682, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19101, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19156, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19608, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19674, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20137, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20176, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20416, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20443, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20488, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20536, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20584, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20642, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (94269) 16777216, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03981, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16695, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16745, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16913, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16971, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18085, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18158, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18469, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18560, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18217, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18254, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18634, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18680, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19100, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19155, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19607, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19673, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18941, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19408, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18990, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19471, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20035, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20074, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20364, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20393, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20137, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20176, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20416, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20443, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20488, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20536, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20584, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20642, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-76451) 33554432, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03980, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16697, EN.Certificate.DegreeTransfer.P005.m1675), (EN.Certificate.SharedKeys.v16747, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16915, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18086, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18159, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18470, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18561, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18219, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18256, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18636, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18682, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19101, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19156, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19608, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19674, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18941, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19408, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18990, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19471, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20035, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20074, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20364, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20393, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20137, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20176, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20416, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20443, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20488, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20536, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20584, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20642, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_123_5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00102 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2832905) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00103, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00396, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00569, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00652, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00711, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00102 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (588743) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00108, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00322, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00565, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00569, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00711, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00102 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-394831) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00105, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00378, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00565, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00652, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00711, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (83445) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00313, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01134, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01476, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02058, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02301, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02600, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02854, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03115, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03361, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (17367) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00322, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00898, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01471, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01476, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02301, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02451, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02842, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02854, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03361, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (9017) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00316, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01129, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01471, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02058, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02301, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02588, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02842, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03115, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03361, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (573029) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00312, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01980, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02451, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02588, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02842, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02600, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02854, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03115, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03361, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141199) 33554432, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00396, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00939, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01518, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01596, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02343, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02475, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02901, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03017, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03461, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1221091) 67108864, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00392, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01139, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01518, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02105, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02343, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02605, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02901, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03215, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03461, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-643145) 67108864, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00391, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01214, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01596, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02105, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02343, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02746, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03017, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03215, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03461, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-305925) 8388608, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00390, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02004, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02475, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02605, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02901, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02746, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03017, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03215, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03461, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (14019) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01134, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03991, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04264, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05247, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05893, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06079, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06422, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08668, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08926, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05531, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06451, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08370, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08948, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09651, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10238, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10647, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10881, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (225887) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01139, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03977, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04264, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05225, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05893, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05509, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06422, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08355, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08926, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06099, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06451, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08690, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08948, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09636, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10238, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10632, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10881, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1372773) 67108864, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01133, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04912, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05225, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05247, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05893, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08237, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08355, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08668, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08926, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08252, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08690, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08370, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08948, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10363, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10632, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10647, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10881, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-752629) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01131, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05107, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06099, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05531, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06451, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08252, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08690, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08370, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08948, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09525, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09636, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09651, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10238, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10363, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10632, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10647, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10881, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-414823) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01132, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05077, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05509, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06079, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06422, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08237, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08355, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08668, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08926, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09525, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09636, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09651, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10238, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10363, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10632, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10647, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10881, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (56755) 33554432, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00939, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03852, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04148, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04171, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04662, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04878, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05776, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04878, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05776, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07353, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07946, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07977, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08194, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-300985) 67108864, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00935, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03990, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04148, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04582, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04662, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05530, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06707, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05530, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06707, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07746, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07946, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08104, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08194, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02224
end
