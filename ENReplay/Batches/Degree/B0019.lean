module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3430209) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03117, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06773, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08073, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0114)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-121885) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11799, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-121885) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11799, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5608933) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03111, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09167, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11799, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0114)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (200315) 8388608, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1341175) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-879207) 16777216, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2823023) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03129, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08445, EN.Certificate.DegreeTransfer.P000.m0127), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (828783) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15204, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-965985) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P000.m0135), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08085, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11500, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14345, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14507, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-965985) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P000.m0135), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08085, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11500, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14345, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14507, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0114)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4238675) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03153, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08344, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11500, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14345, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5834235) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03150, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08452, EN.Certificate.DegreeTransfer.P000.m0127), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14345, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3067921) 33554432, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03148, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09161, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14507, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-642057) 16777216, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03170, EN.Certificate.DegreeTransfer.P000.m0137), (EN.Certificate.SharedKeys.v06689, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08090, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10460, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10495, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0138), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14350, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14516, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0140), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-642057) 16777216, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03170, EN.Certificate.DegreeTransfer.P000.m0137), (EN.Certificate.SharedKeys.v06689, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08090, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10460, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10495, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0138), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14350, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14516, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0140), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0114)]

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

end EN.Certificate.ReplayDegreeRows.Rows01216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1608877) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03166, EN.Certificate.DegreeTransfer.P000.m0137), (EN.Certificate.SharedKeys.v08378, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10460, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10495, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11021, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0141), (EN.Certificate.SharedKeys.v14350, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11804, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0142), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1608877) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03166, EN.Certificate.DegreeTransfer.P000.m0137), (EN.Certificate.SharedKeys.v08378, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10460, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10495, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11021, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0141), (EN.Certificate.SharedKeys.v14350, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11804, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0142), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3659123) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03164, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09173, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P000.m0143), (EN.Certificate.SharedKeys.v14516, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P000.m0144), (EN.Certificate.SharedKeys.v14745, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v14713, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0140), (EN.Certificate.SharedKeys.v11804, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0142), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-915957) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03191, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06696, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11512, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10523, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14355, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14512, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14709, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15215, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15481, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1385985) 16777216, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03186, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06722, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11512, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10565, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14355, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14512, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14741, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15215, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15496, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-375481) 8388608, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03182, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08385, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11512, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11040, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14355, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14709, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14741, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15481, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15496, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-8617243) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03179, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08458, EN.Certificate.DegreeTransfer.P000.m0127), (EN.Certificate.SharedKeys.v10523, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v10565, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v11040, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14355, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11223, EN.Certificate.DegreeTransfer.P000.m0144), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15215, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15481, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15496, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-638143) 33554432, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03177, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09118, EN.Certificate.DegreeTransfer.P000.m0146), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14512, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14709, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14741, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11223, EN.Certificate.DegreeTransfer.P000.m0144), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15215, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15481, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15496, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-541681) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03212, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08101, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-280465) 33554432, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03207, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06786, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08101, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v15434, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2824489) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03203, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08350, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11776, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15434, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-156873) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03200, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P000.m0127), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11776, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15434, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3228897) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03198, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09147, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14794, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0112), (EN.Certificate.SharedKeys.v11776, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15434, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-502949) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5388297) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03225, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06793, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15506, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2738699) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15506, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2738699) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15506, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-707695) 33554432, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15506, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-405505) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03241, EN.Certificate.DegreeTransfer.P000.m0135), (EN.Certificate.SharedKeys.v06729, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14379, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14507, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0114)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-405505) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03241, EN.Certificate.DegreeTransfer.P000.m0135), (EN.Certificate.SharedKeys.v06729, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14379, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14507, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157567) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03237, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08472, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11071, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14379, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0147), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0114)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1157567) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03237, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08472, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v11071, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14379, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0147), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1795691) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03235, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09094, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14507, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0145), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0121), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0131), (EN.Certificate.SharedKeys.v15500, EN.Certificate.DegreeTransfer.P000.m0147), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-460757) 8388608, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03257, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06735, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08127, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v13952, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12868, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3503795) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03253, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v06799, EN.Certificate.DegreeTransfer.P000.m0115), (EN.Certificate.SharedKeys.v08127, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P000.m0117), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v12979, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15446, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1031037) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03249, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08411, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10989, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13952, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11782, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15446, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1031037) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03249, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08411, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10989, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v13952, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11782, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15446, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (259717) 8388608, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03247, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09105, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v12868, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v12979, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P000.m0134), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0109), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14752, EN.Certificate.DegreeTransfer.P000.m0111), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15226, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11782, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15446, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1206361) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P000.m0135), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08133, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1206361) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P000.m0135), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P000.m0099), (EN.Certificate.SharedKeys.v08133, EN.Certificate.DegreeTransfer.P000.m0100), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0103), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0104), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (548623) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11772, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (548623) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P000.m0133), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P000.m0123), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0101), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0116), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0102), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P000.m0124), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0105), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0118), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P000.m0106), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11772, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0114)]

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

end EN.Certificate.ReplayDegreeRows.Rows01248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1961849) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03263, EN.Certificate.DegreeTransfer.P000.m0098), (EN.Certificate.SharedKeys.v09142, EN.Certificate.DegreeTransfer.P000.m0129), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P000.m0107), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P000.m0119), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P000.m0108), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0125), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0136), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0120), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0110), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0128), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0139), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0132), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0130), (EN.Certificate.SharedKeys.v11772, EN.Certificate.DegreeTransfer.P000.m0126), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0113), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0122), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0114)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03274 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4289311) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P000.m0148), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14399, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14539, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0164)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-4289311) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03274 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-649999) 16777216, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03277, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v09028, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14399, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0164)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-649999) 16777216, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03274 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3966047) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03275, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12084, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14539, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0164)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3456499) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08141, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10733, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14542, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14887, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3118189) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03296, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06836, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08141, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14542, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1840641) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03292, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08935, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10733, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14887, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2709673) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03289, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v09034, EN.Certificate.DegreeTransfer.P000.m0183), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1140611) 16777216, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03287, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12089, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14542, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14887, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (148665) 33554432, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03318, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06824, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14070, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14409, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14542, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0164)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-128771) 8388608, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03314, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06843, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14083, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14409, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13208, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14542, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0164)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1778699) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03310, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v09041, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13401, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14070, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14083, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14409, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15434, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1778699) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-301321) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03308, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12036, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13208, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14542, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15434, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01264
end
