module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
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
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02149 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (1254279) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07559, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02149 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (1254279) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07559, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02149 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-3597367) 33554432, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02152, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05864, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02149 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2070585) 16777216, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02150, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08538, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02165 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2437425) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02176, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04607, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06557, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06557, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09008, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06760, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12359, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v13410, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12954, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02165 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (603531) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02171, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05290, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06557, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07492, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09008, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12067, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09841, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10989, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13410, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02165 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (603531) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02171, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05290, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06557, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07492, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09008, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12067, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09841, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10989, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13410, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02165 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (81249) 33554432, #[(⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02168, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05874, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06760, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12067, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12812, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12954, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02165 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1709) 32768, #[(⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02166, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08550, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12359, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09841, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09841, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12632, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v10989, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13410, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12812, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12954, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13788, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14012, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02181 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-5284219) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02196, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04613, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06578, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06747, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09278, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12192, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12365, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12724, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13454, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12947, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02181 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-3352723) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02191, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05325, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07552, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08768, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09278, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12192, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09967, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12724, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13454, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13578, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02181 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-11259199) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02187, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05395, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06578, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07552, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08789, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12192, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v10016, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13454, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02181 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (1425013) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02184, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05850, EN.Certificate.DegreeTransfer.P003.m1006), (EN.Certificate.SharedKeys.v06747, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08768, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09278, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08789, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12192, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v12947, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13578, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02181 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-2465817) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02182, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08563, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12365, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09967, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12724, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10016, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13454, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v12947, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13578, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13781, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14294, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1770581) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00526, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02213, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03277, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-408345) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00531, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01449, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01752, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03275, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03277, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-408345) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00531, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01449, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01752, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03275, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03277, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-171661) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00528, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02205, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03275, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02202 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2420823) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02213, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04620, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09028, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12423, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1008), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02202 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (10455) 8388608, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02208, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05262, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07474, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09028, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12084, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m1010), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1008), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02202 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (10455) 8388608, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02208, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05262, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07474, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09028, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12084, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m1010), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1008), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02202 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-65747) 33554432, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02205, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05880, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12084, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12826, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m1010), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1008), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m1011), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02202 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-5047581) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02203, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08596, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12423, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12826, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m1010), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1008), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m1011), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-10051161) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00542, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02233, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02846, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02888, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03310, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03207, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03549, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03562, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03666, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1692277) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00561, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01465, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01760, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02807, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03287, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02846, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03310, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03549, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03666, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-558191) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00551, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01502, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01760, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02862, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03287, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02888, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03310, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03562, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03666, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-52397) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00545, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02089, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02807, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02862, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03287, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03207, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03549, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03562, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03666, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02218 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1365425) 33554432, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02233, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04625, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06592, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06606, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09041, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06786, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09304, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09331, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12210, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12428, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v13401, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13809, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02218 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-3284149) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02228, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05269, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06592, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07485, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09041, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08810, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09304, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12089, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12210, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10983, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13401, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13606, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13809, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02218 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (123733) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02224, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05297, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06606, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07485, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09041, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08852, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09331, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12089, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12210, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v10983, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13401, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m1011), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02218 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (188121) 16777216, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02221, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05857, EN.Certificate.DegreeTransfer.P003.m1006), (EN.Certificate.SharedKeys.v06786, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08810, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09304, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08852, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09331, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12089, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12210, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13606, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13809, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m1011), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02218 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-7063069) 33554432, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02219, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08609, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12428, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v10983, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13401, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13606, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13809, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m1011), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m1009), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-804511) 8388608, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00577, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02254, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02934, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03099, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03524, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03703, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-64329) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00596, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01523, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02788, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02934, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03524, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03703, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2060803) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00586, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01660, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03703, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-3561735) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00580, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02031, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02788, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03099, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03524, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03703, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02239 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2715603) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02254, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04631, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06613, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06766, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09298, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12223, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12434, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02239 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-331995) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02249, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05304, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06613, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07528, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08803, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09298, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12223, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02239 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-862115) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02245, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05402, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07528, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12223, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02239 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (1517953) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02242, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05821, EN.Certificate.DegreeTransfer.P003.m1006), (EN.Certificate.SharedKeys.v06766, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08803, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09298, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12223, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02239 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-2216257) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02240, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08643, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12434, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-3072649) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00636, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02271, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v03010, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03010, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03483, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03117, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03731, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-989543) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00645, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01581, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01808, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02864, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03394, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03010, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03483, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03731, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-989543) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00645, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01581, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01808, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v02864, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03394, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03010, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03483, EN.Certificate.DegreeTransfer.P003.m1007), (EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03731, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-7304063) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00639, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02052, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02864, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02864, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03394, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03117, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03731, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02260 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-9744189) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02271, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04637, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06627, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06627, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09082, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06773, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12229, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12440, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v13449, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02260 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-996047) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02266, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05332, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06627, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07541, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09082, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08824, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12114, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12229, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v11053, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13449, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02260 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-996047) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02266, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05332, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06627, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07541, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v09082, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08824, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12114, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12229, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v11053, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13449, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02260 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-2858119) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02263, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05828, EN.Certificate.DegreeTransfer.P003.m1006), (EN.Certificate.SharedKeys.v06773, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08824, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08824, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12114, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12229, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02260 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (247079) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02261, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08650, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12440, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v11053, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13449, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13611, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-539465) 8388608, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00687, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02287, EN.Certificate.DegreeTransfer.P003.m1012), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03763, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1978923) 67108864, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00690, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02283, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03763, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-298517) 16777216, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P001.m0602), (EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P003.m1022), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03763, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-298517) 16777216, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P001.m0602), (EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P003.m1022), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03763, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02276 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-104167) 2097152, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02287, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04642, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12235, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12471, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02276 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (267961) 8388608, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02283, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05884, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12235, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13030, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02276 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (1379467) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12235, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02276 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1379467) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12235, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02276 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-3343545) 33554432, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02277, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v11982, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12471, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13030, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1035257) 16777216, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00713, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02303, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03661, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03775, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-1985651) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00709, EN.Certificate.DegreeTransfer.P003.m1055), (EN.Certificate.SharedKeys.v02334, EN.Certificate.DegreeTransfer.P003.m1012), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03399, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03661, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03775, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1985651) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00709, EN.Certificate.DegreeTransfer.P003.m1055), (EN.Certificate.SharedKeys.v02334, EN.Certificate.DegreeTransfer.P003.m1012), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03399, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03661, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03775, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1127715) 33554432, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00707, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02411, EN.Certificate.DegreeTransfer.P003.m1056), (EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03775, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1415753) 33554432, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02303, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04647, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09364, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12240, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12476, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00944
end
