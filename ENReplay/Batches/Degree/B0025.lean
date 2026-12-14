module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P007
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00153, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00780, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00919, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01304, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01552, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01324, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01721, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1621405) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00151, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00834, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00965, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01324, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01324, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01721, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (620849) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00746, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03792, EN.Certificate.DegreeTransfer.P004.m1369), (EN.Certificate.SharedKeys.v03844, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v03844, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04157, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v03860, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04401, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v03862, EN.Certificate.DegreeTransfer.P004.m1370), (EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04402, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04188, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04480, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-554303) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 61, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00739, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03821, EN.Certificate.DegreeTransfer.P004.m1371), (EN.Certificate.SharedKeys.v03862, EN.Certificate.DegreeTransfer.P004.m1370), (EN.Certificate.SharedKeys.v04082, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04082, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04326, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04402, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04106, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04188, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04454, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04480, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-250607) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00742, EN.Certificate.DegreeTransfer.P004.m1293), (EN.Certificate.SharedKeys.v03801, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03844, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04075, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04157, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04080, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04325, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04401, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04082, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04326, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04402, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04454, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04480, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-250607) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00742, EN.Certificate.DegreeTransfer.P004.m1293), (EN.Certificate.SharedKeys.v03801, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03844, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04075, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04157, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04080, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04325, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04401, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04082, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04326, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04402, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04454, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04480, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-190289) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00740, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03818, EN.Certificate.DegreeTransfer.P004.m1294), (EN.Certificate.SharedKeys.v03860, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04080, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04080, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04325, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04401, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04106, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04188, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04454, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04480, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (93505490754946958708315791066522253) 6928187166872959493434445777785061376, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03822, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15945, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15985, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16159, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16193, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16193, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16803, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17094, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16197, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16323, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17475, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17537, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17620, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1171310688386536190373829805) 316912650057057350374175801344, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03821, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15960, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15985, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16145, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16159, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16267, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16267, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17063, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17094, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16272, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16323, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17522, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17537, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17620, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-222240120066981408667591384489185505) 6928187166872959493434445777785061376, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03820, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15969, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16145, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16159, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16340, EN.Certificate.DegreeTransfer.P004.m1374), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17620, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-374915) 33554432, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03819, EN.Certificate.DegreeTransfer.P004.m1376), (EN.Certificate.SharedKeys.v16178, EN.Certificate.DegreeTransfer.P004.m1375), (EN.Certificate.SharedKeys.v16193, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16267, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16779, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16803, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17063, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17094, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16780, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17457, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17475, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17522, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17537, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17620, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-374915) 33554432, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03819, EN.Certificate.DegreeTransfer.P004.m1376), (EN.Certificate.SharedKeys.v16178, EN.Certificate.DegreeTransfer.P004.m1375), (EN.Certificate.SharedKeys.v16193, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16267, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16779, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16803, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17063, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17094, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16780, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17457, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17475, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17522, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17537, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17620, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-977787) 67108864, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03818, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v16182, EN.Certificate.DegreeTransfer.P004.m1377), (EN.Certificate.SharedKeys.v16197, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16272, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16323, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16340, EN.Certificate.DegreeTransfer.P004.m1374), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16780, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16780, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17457, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17475, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17522, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17537, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17620, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_61_5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (4309793) 67108864, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00265, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00859, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01270, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01931, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02195, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01408, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02201, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02771, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03083, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2907681) 33554432, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00268, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00853, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01270, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01397, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02195, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01937, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02201, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02756, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03083, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7164691) 67108864, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00263, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01066, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01937, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01408, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02201, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02544, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02756, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02771, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03083, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3332223) 67108864, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00264, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01061, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01397, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01931, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02195, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02544, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02756, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02771, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03083, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-119971) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00859, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03828, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04049, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04115, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04619, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04808, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05331, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05615, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06549, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04827, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05359, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05643, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06584, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07188, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07558, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07706, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08059, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5450481) 67108864, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00858, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03896, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v04049, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04531, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04619, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05036, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05331, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06297, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06549, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05054, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05359, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06332, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06584, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07468, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07558, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07859, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08059, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1081443) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00857, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03941, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04115, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04531, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04619, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05441, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05615, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06297, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06549, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05465, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05643, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06332, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06584, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07622, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07706, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07859, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08059, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-178525) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00856, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04726, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04808, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05036, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05331, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05441, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05615, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06297, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06549, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07070, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07188, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07468, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07558, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07622, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07706, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07859, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08059, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1715413) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00855, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04738, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04827, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05054, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05359, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05465, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05643, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06332, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06584, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07070, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07188, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07468, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07558, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07622, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07706, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07859, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08059, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-24516214182059781514113482111) 633825300114114700748351602688, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03828, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15946, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15987, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15998, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16161, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16194, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16320, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16364, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16599, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16198, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16807, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16198, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16807, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16810, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17103, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17158, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17379, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17478, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17540, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17566, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17621, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2485889) 67108864, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03827, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15961, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15987, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16146, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16161, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16269, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16320, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16562, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16599, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16568, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17068, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16568, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17068, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17072, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17103, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17340, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17379, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17525, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17540, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17590, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17621, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (180312582142390221473058104145757) 5111167220120220946834707324076032, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03826, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15970, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15998, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16146, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16161, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16337, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16364, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16562, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16599, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16342, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16568, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17123, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16342, EN.Certificate.DegreeTransfer.P004.m1374), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16568, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17123, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17127, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17158, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17340, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17379, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17551, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17566, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17590, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17621, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (636784224427366794220236288585653) 15333501660360662840504121972228096, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2355, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03825, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v16180, EN.Certificate.DegreeTransfer.P004.m1375), (EN.Certificate.SharedKeys.v16194, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16269, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16320, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16337, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16364, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16562, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16599, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16783, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16807, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17068, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17123, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16783, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16807, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17068, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17123, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17460, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17478, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17525, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17540, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17551, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17566, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17590, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17621, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (6129249) 67108864, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03824, EN.Certificate.DegreeTransfer.P004.m1366), (EN.Certificate.SharedKeys.v16183, EN.Certificate.DegreeTransfer.P004.m1367), (EN.Certificate.SharedKeys.v16198, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16342, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16568, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16783, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16807, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17068, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17123, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16786, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16810, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17072, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17103, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17127, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17158, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17340, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17379, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17460, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17478, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17525, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17540, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17551, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17566, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17590, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17621, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (6129249) 67108864, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03824, EN.Certificate.DegreeTransfer.P004.m1366), (EN.Certificate.SharedKeys.v16183, EN.Certificate.DegreeTransfer.P004.m1367), (EN.Certificate.SharedKeys.v16198, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16342, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16568, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16605, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16783, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16807, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17068, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17099, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17123, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17154, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17335, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17374, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16786, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16810, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17072, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17103, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17127, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17158, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17340, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17379, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17460, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17478, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17525, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17540, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17551, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17566, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17590, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17621, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00027, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00017, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00015 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1709809) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 4]⟩, -1), (⟨4, 13, 2, 2, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00016, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00234, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00407, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00473, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00578, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00015 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1474341) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 3]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00030, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00116, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00272, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00407, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00578, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00015 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-403789) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00020, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00164, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00272, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00473, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00578, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-334375) 33554432, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00234, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00875, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01252, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01911, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02158, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01429, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02259, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02783, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03064, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (10491) 8388608, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00244, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00816, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01252, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01377, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v02158, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01974, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02259, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02722, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03064, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1336191) 67108864, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00232, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01011, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01974, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01429, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02259, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02515, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02722, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02783, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03064, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2115547) 67108864, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00233, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01082, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01377, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v01911, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02158, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v02515, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02722, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02783, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03064, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-506655) 16777216, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00875, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03833, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04067, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04121, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04636, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04839, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04839, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07214, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07563, EN.Certificate.DegreeTransfer.P004.m1378), (EN.Certificate.SharedKeys.v07710, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v08065, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (220185) 16777216, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00874, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03886, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v04067, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04543, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04636, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05049, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06402, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05049, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06402, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07473, EN.Certificate.DegreeTransfer.P004.m1380), (EN.Certificate.SharedKeys.v07563, EN.Certificate.DegreeTransfer.P004.m1378), (EN.Certificate.SharedKeys.v07865, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08065, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-452753) 33554432, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00873, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03954, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04121, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04543, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04636, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05484, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06402, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05484, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06402, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07626, EN.Certificate.DegreeTransfer.P004.m1381), (EN.Certificate.SharedKeys.v07710, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v07865, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08065, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1348557) 67108864, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00872, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04745, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04839, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05049, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05484, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06402, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07096, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07214, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07473, EN.Certificate.DegreeTransfer.P004.m1380), (EN.Certificate.SharedKeys.v07563, EN.Certificate.DegreeTransfer.P004.m1378), (EN.Certificate.SharedKeys.v07626, EN.Certificate.DegreeTransfer.P004.m1381), (EN.Certificate.SharedKeys.v07710, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v07865, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08065, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1348557) 67108864, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00872, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04745, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04839, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05049, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05484, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06402, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06654, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07096, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07214, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07473, EN.Certificate.DegreeTransfer.P004.m1380), (EN.Certificate.SharedKeys.v07563, EN.Certificate.DegreeTransfer.P004.m1378), (EN.Certificate.SharedKeys.v07626, EN.Certificate.DegreeTransfer.P004.m1381), (EN.Certificate.SharedKeys.v07710, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v07865, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08065, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-412841600573688508784578620499) 10141204801825835211973625643008, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03833, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15947, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15990, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15999, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16164, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16200, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16200, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16200, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17482, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17541, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17567, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (472571040316135439973380099561884199) 24288266630011289939358529204009304064, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03832, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15962, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15990, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16148, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16164, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17526, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17541, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (6603983198876093388794422973) 2535301200456458802993406410752, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03831, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15972, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15999, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16148, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16164, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P004.m1374), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17552, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17567, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-635071384493989435930320331139052263) 24288266630011289939358529204009304064, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03830, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16184, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16200, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16790, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16790, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17464, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17482, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17526, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17541, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17552, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17567, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1754709) 67108864, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03830, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16184, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16200, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16790, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16790, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17464, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17482, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17526, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17541, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17552, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17567, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1754709) 67108864, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03830, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16184, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16200, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16578, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16615, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16790, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16790, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16814, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17079, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17110, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17134, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17165, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17351, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17390, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17464, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17482, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17526, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17541, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17552, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17567, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00081 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3522645) 67108864, #[(⟨3, 7, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00083, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00303, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00536, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00609, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00689, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00081 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2796171) 67108864, #[(⟨3, 7, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00089, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00288, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00536, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00584, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00689, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00081 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-946091) 67108864, #[(⟨3, 7, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 3, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00082, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00455, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00584, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00609, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00689, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1629447) 33554432, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00303, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00891, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01461, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02291, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02435, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1647613) 33554432, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00302, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01118, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01461, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02048, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02291, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02563, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03109, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-135603) 33554432, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00301, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01182, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02048, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02291, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03109, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1951517) 67108864, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00300, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01968, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02435, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02563, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03109, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (231379) 33554432, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00891, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03838, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04131, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04646, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04857, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04857, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07330, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07916, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-304487) 67108864, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00890, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03972, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04131, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04565, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04646, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07716, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07916, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (278867) 33554432, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00889, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04003, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04565, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04646, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07754, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-24971) 4194304, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00888, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04788, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04857, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07220, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07330, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07716, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07916, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07754, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-24971) 4194304, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00888, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04788, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04857, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07220, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07330, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07716, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07916, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07754, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1267645) 33554432, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03838, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15948, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16001, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16166, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1398), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1400), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17502, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17599, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17605, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17640, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (263969) 33554432, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03837, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15975, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16001, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16152, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16166, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17568, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17599, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17623, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17640, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1113187) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03836, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15980, EN.Certificate.DegreeTransfer.P004.m1430), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16152, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16166, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1434), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1400), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17605, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17623, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17640, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_63_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (19167) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03835, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16191, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17483, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17502, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17568, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17599, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17605, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17623, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17640, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01648
end
