module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-229037) 4194304, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02867, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06480, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07930, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10221, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13164, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13682, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-48257) 1048576, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02864, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08824, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13164, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1766229) 33554432, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02862, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08852, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13208, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13682, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02882 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-671877) 33554432, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02897, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07943, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11288, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14083, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02882 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2180935) 33554432, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02892, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06417, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11288, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14083, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02882 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1370995) 67108864, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02888, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06606, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07943, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14083, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02882 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1359055) 33554432, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02885, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08831, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11288, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14083, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02882 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-167211) 8388608, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02883, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02903 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1171859) 16777216, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02918, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05733, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07905, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07936, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10787, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10098, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11294, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13176, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10131, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13214, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14627, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02903 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1627671) 67108864, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02913, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06452, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07905, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10240, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10787, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10460, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11294, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13649, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12664, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13214, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13694, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02903 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1325469) 16777216, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02909, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06522, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07936, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10240, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10787, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12628, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13176, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13649, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10593, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13694, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14801, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02903 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-437041) 8388608, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02906, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08726, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10098, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10460, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11294, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12628, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13176, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13649, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13545, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14627, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14801, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02903 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1583411) 67108864, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02904, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08859, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10131, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v12664, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13214, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10593, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13694, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13545, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14627, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14801, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02924 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1236589) 16777216, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14600, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02924 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-805197) 16777216, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02934, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06613, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02924 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-586399) 16777216, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02930, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06634, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02924 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-113205) 16777216, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14600, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02924 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2871459) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14600, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02945 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6219589) 67108864, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02954, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v05747, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14605, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02945 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-975199) 33554432, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02949, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06620, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10254, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02945 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-975199) 33554432, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02949, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06620, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10254, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02945 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-641061) 33554432, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13479, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14605, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02945 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-641061) 33554432, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13479, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14605, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02958 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-572477) 4194304, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02973, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05759, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07962, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07994, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10837, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10098, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v11320, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13253, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10164, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13294, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14627, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02958 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13961597) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02968, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06487, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07962, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10240, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10837, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10495, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11320, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13687, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12696, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13294, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13694, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02958 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1328125) 16777216, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02964, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06494, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07994, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10240, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10837, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12685, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13253, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13687, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10509, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13694, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14833, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02958 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-8330327) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02961, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08698, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10098, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10495, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11320, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12685, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13253, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13687, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13512, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14627, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14833, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02958 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3300513) 16777216, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02959, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08873, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10164, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12696, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13294, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10509, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13694, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13512, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14627, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14833, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02979 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4974239) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07968, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v11327, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14190, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10150, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14622, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15040, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02979 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3779077) 33554432, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02989, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06529, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07968, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10264, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10586, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11327, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14190, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02979 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5272537) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02985, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06641, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10264, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14190, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10691, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15040, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02979 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1742027) 16777216, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10586, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11327, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14190, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13484, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14622, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15040, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02979 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4568501) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02980, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08740, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10150, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10691, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13484, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14622, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15040, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03000 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1710043) 33554432, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03015, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07975, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03000 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3815757) 33554432, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03010, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06627, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07975, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10271, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03000 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4938643) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03006, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10271, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03000 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3781863) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03000 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-7765811) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03001, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08880, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03021 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-707021) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03030, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v05797, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v08022, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v08022, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03021 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (606669) 67108864, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03025, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06459, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v08022, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P000.m0097), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03021 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (606669) 67108864, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03025, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06459, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v08022, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P000.m0097), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03021 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (483133) 67108864, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03021 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (483133) 67108864, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03034 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1321601) 33554432, #[(⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03049, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05802, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v08028, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v08035, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03034 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-666249) 67108864, #[(⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03044, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06466, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v08028, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03034 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-838437) 16777216, #[(⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03040, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06501, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v08035, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03034 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (125761) 33554432, #[(⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03037, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08894, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03034 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (654125) 16777216, #[(⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03055 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3207577) 67108864, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03055 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-342291) 16777216, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03065, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06508, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03055 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2012319) 33554432, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03055 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-277849) 4194304, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03055 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4795679) 67108864, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03076 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1675671) 16777216, #[(⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03085, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v05816, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15418, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03076 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-94047) 2097152, #[(⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03080, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06543, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10259, EN.Certificate.DegreeTransfer.P000.m0097), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15256, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15418, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03076 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-94047) 2097152, #[(⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03080, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06543, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10259, EN.Certificate.DegreeTransfer.P000.m0097), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15256, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15418, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03076 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-423737) 33554432, #[(⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03077, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08754, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13533, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15256, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15418, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03076 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-423737) 33554432, #[(⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03077, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08754, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P000.m0091), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13533, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P000.m0092), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15256, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15418, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03089 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (237683) 8388608, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14684, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03089 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2676203) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03099, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06766, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03089 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2207709) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14684, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03089 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-918707) 33554432, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03092, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08438, EN.Certificate.DegreeTransfer.P000.m0127), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03089 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1608129) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14684, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2398165) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03121, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08073, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0114)]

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

end EN.Certificate.ReplayDegreeRows.Rows01200
end
