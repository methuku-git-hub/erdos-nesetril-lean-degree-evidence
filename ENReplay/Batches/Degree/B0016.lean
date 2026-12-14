module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-3031253) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02437, EN.Certificate.DegreeTransfer.P003.m1105), (EN.Certificate.SharedKeys.v06175, EN.Certificate.DegreeTransfer.P003.m1106), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09673, EN.Certificate.DegreeTransfer.P003.m1104), (EN.Certificate.SharedKeys.v10145, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-2070677) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02457, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04863, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07308, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12456, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07308, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12476, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1107), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1108), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (177045) 8388608, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02450, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06094, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07308, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12378, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12476, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-3338655) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02452, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06169, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12348, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12456, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1110), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1107), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-3338655) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02452, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06169, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12348, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12456, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1110), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1107), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (177045) 8388608, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02450, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06094, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07308, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12378, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12476, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14502, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-526451) 8388608, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02472, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04874, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07314, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12460, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07367, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12486, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-189783) 16777216, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02468, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v06075, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07314, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12855, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12389, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12486, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-754837) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02464, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06182, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12353, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12460, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12855, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-754837) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02464, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06182, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12353, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12460, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12855, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13170, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1720493) 33554432, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02462, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v06125, EN.Certificate.DegreeTransfer.P003.m1103), (EN.Certificate.SharedKeys.v07367, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12389, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12486, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P003.m1104), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13300, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14520, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-3142585) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02488, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04880, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07320, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07343, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07343, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12465, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13183, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07379, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12481, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-596003) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02484, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v06100, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07320, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09659, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09659, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12868, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13183, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12383, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12481, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-4536337) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02480, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06118, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07343, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09659, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12359, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12465, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12868, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13183, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12954, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-4536337) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02480, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06118, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07343, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09659, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10105, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12359, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12465, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12868, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13183, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12954, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-5777373) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02478, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v06195, EN.Certificate.DegreeTransfer.P003.m1103), (EN.Certificate.SharedKeys.v07379, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12383, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12481, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P003.m1104), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13260, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v12954, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14526, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-828035) 16777216, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02501, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04895, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07385, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12497, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07385, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12506, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1107), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1108), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-2298813) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02494, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06106, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07385, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12423, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12506, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (132235) 33554432, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02496, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06201, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12407, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12497, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1110), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1107), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (132235) 33554432, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02496, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06201, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12407, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12497, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1110), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1107), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2298813) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02494, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06106, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07385, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12423, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12506, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14532, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1457159) 16777216, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02510, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04900, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12501, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12501, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14597, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-1327991) 33554432, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5911, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02506, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06131, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12412, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12501, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14536, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14597, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1327991) 33554432, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02506, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06131, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12412, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12501, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14536, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14597, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1327991) 33554432, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02506, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06131, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12412, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12501, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14536, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14597, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1327991) 33554432, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02506, EN.Certificate.DegreeTransfer.P003.m1109), (EN.Certificate.SharedKeys.v06131, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07396, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12412, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12501, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14536, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14597, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1445573) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02516, EN.Certificate.DegreeTransfer.P003.m1111), (EN.Certificate.SharedKeys.v05409, EN.Certificate.DegreeTransfer.P003.m1112), (EN.Certificate.SharedKeys.v07564, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P003.m1114), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09508, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P003.m1120), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-3648914119411488989586830346047917033) 24288266630011289939358529204009304064, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02521, EN.Certificate.DegreeTransfer.P003.m1128), (EN.Certificate.SharedKeys.v05466, EN.Certificate.DegreeTransfer.P003.m1129), (EN.Certificate.SharedKeys.v07564, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v07564, EN.Certificate.DegreeTransfer.P003.m1131), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m1133), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v12818, EN.Certificate.DegreeTransfer.P003.m1134), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P003.m1135), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (961453503700860627768308471056027847) 24288266630011289939358529204009304064, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02514, EN.Certificate.DegreeTransfer.P003.m1111), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P003.m1137), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P003.m1114), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P003.m1138), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v07623, EN.Certificate.DegreeTransfer.P003.m1139), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v12818, EN.Certificate.DegreeTransfer.P003.m1134), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P003.m1140), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1445573) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02516, EN.Certificate.DegreeTransfer.P003.m1111), (EN.Certificate.SharedKeys.v05409, EN.Certificate.DegreeTransfer.P003.m1112), (EN.Certificate.SharedKeys.v07564, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P003.m1114), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09508, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P003.m1120), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (2656509) 67108864, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02514, EN.Certificate.DegreeTransfer.P003.m1111), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P003.m1137), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P003.m1114), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P003.m1138), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v07623, EN.Certificate.DegreeTransfer.P003.m1139), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v12818, EN.Certificate.DegreeTransfer.P003.m1134), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P003.m1140), (EN.Certificate.SharedKeys.v13618, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14634, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1455626008760744795639127928430845853) 6928187166872959493434445777785061376, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02535, EN.Certificate.DegreeTransfer.P003.m1128), (EN.Certificate.SharedKeys.v05416, EN.Certificate.DegreeTransfer.P003.m1112), (EN.Certificate.SharedKeys.v07570, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v07570, EN.Certificate.DegreeTransfer.P003.m1114), (EN.Certificate.SharedKeys.v10314, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P003.m1120), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v12780, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1141), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (3346779) 33554432, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02530, EN.Certificate.DegreeTransfer.P003.m1142), (EN.Certificate.SharedKeys.v05471, EN.Certificate.DegreeTransfer.P003.m1129), (EN.Certificate.SharedKeys.v07570, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v09607, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10314, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v07588, EN.Certificate.DegreeTransfer.P003.m1131), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P003.m1143), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P003.m1144), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P003.m1135), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (3346779) 33554432, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02530, EN.Certificate.DegreeTransfer.P003.m1142), (EN.Certificate.SharedKeys.v05471, EN.Certificate.DegreeTransfer.P003.m1129), (EN.Certificate.SharedKeys.v07570, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v09607, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10314, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v07588, EN.Certificate.DegreeTransfer.P003.m1131), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P003.m1143), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P003.m1144), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1123), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P003.m1135), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-13319147072889654220321469078566925) 866023395859119936679305722223132672, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02527, EN.Certificate.DegreeTransfer.P003.m1142), (EN.Certificate.SharedKeys.v05442, EN.Certificate.DegreeTransfer.P003.m1145), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v07588, EN.Certificate.DegreeTransfer.P003.m1131), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P003.m1138), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v07607, EN.Certificate.DegreeTransfer.P003.m1146), (EN.Certificate.SharedKeys.v12780, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P003.m1135), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P003.m1147), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1141), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1032115) 67108864, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02527, EN.Certificate.DegreeTransfer.P003.m1142), (EN.Certificate.SharedKeys.v05442, EN.Certificate.DegreeTransfer.P003.m1145), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v07588, EN.Certificate.DegreeTransfer.P003.m1131), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P003.m1138), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P003.m1132), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v07607, EN.Certificate.DegreeTransfer.P003.m1146), (EN.Certificate.SharedKeys.v12780, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P003.m1135), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P003.m1147), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m1141), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14639, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-1339239372762452200573451582729) 20282409603651670423947251286016, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02546, EN.Certificate.DegreeTransfer.P003.m1148), (EN.Certificate.SharedKeys.v05428, EN.Certificate.DegreeTransfer.P003.m1112), (EN.Certificate.SharedKeys.v07577, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v07581, EN.Certificate.DegreeTransfer.P003.m1149), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09527, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v13533, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P003.m1120), (EN.Certificate.SharedKeys.v12802, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1150), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1107793) 16777216, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02546, EN.Certificate.DegreeTransfer.P003.m1148), (EN.Certificate.SharedKeys.v05428, EN.Certificate.DegreeTransfer.P003.m1112), (EN.Certificate.SharedKeys.v07577, EN.Certificate.DegreeTransfer.P003.m1113), (EN.Certificate.SharedKeys.v07581, EN.Certificate.DegreeTransfer.P003.m1149), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09527, EN.Certificate.DegreeTransfer.P003.m1116), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P003.m1117), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v13533, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P003.m1120), (EN.Certificate.SharedKeys.v12802, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1150), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (19361) 4194304, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02542, EN.Certificate.DegreeTransfer.P003.m1148), (EN.Certificate.SharedKeys.v05435, EN.Certificate.DegreeTransfer.P003.m1137), (EN.Certificate.SharedKeys.v07581, EN.Certificate.DegreeTransfer.P003.m1149), (EN.Certificate.SharedKeys.v09527, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09548, EN.Certificate.DegreeTransfer.P003.m1151), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1152), (EN.Certificate.SharedKeys.v13533, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P003.m1139), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P003.m1134), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1150), (EN.Certificate.SharedKeys.v10406, EN.Certificate.DegreeTransfer.P003.m1147), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (19361) 4194304, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02542, EN.Certificate.DegreeTransfer.P003.m1148), (EN.Certificate.SharedKeys.v05435, EN.Certificate.DegreeTransfer.P003.m1137), (EN.Certificate.SharedKeys.v07581, EN.Certificate.DegreeTransfer.P003.m1149), (EN.Certificate.SharedKeys.v09527, EN.Certificate.DegreeTransfer.P003.m1130), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P003.m1115), (EN.Certificate.SharedKeys.v09548, EN.Certificate.DegreeTransfer.P003.m1151), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1118), (EN.Certificate.SharedKeys.v12766, EN.Certificate.DegreeTransfer.P003.m1152), (EN.Certificate.SharedKeys.v13533, EN.Certificate.DegreeTransfer.P003.m1119), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P003.m1139), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P003.m1134), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1150), (EN.Certificate.SharedKeys.v10406, EN.Certificate.DegreeTransfer.P003.m1147), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (388307167008012314990028444358859) 3833375415090165710126030493057024, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02540, EN.Certificate.DegreeTransfer.P003.m1128), (EN.Certificate.SharedKeys.v05485, EN.Certificate.DegreeTransfer.P003.m1153), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P003.m1120), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P003.m1133), (EN.Certificate.SharedKeys.v12802, EN.Certificate.DegreeTransfer.P003.m1121), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P003.m1139), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P003.m1122), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P003.m1134), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1150), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P003.m1146), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P003.m1124), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P003.m1135), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P003.m1125), (EN.Certificate.SharedKeys.v10406, EN.Certificate.DegreeTransfer.P003.m1147), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1126), (EN.Certificate.SharedKeys.v13592, EN.Certificate.DegreeTransfer.P003.m1136), (EN.Certificate.SharedKeys.v14644, EN.Certificate.DegreeTransfer.P003.m1127)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-994897) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07627, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13030, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-994897) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07627, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13030, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-463609) 16777216, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02555, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06333, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P003.m1155), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-463609) 16777216, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02555, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06333, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P003.m1155), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1685919) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02553, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08296, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13030, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P003.m1155), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14720, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (433505) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07631, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09619, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13041, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13479, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-276479) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02575, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05518, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07631, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07730, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13041, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (96863) 2097152, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02571, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06347, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P003.m1155), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1354857) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02568, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06228, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09619, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v07730, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12849, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13479, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P003.m1155), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1857919) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02566, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08301, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13041, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13479, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P003.m1155), (EN.Certificate.SharedKeys.v14734, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14759, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3213343) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07637, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09806, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (14877) 33554432, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02596, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07637, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07743, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12855, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4234691) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02592, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06340, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12855, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14654, EN.Certificate.DegreeTransfer.P000.m0033), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2779463) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02589, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06354, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v07743, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12843, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12855, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10387, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14654, EN.Certificate.DegreeTransfer.P000.m0033), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2261777) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02587, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09806, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10387, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14654, EN.Certificate.DegreeTransfer.P000.m0033), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14773, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3136629) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02614, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05532, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07644, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13047, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3136629) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02614, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05532, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07644, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P003.m1154), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13047, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-249195) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02610, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06270, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12535, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14675, EN.Certificate.DegreeTransfer.P000.m0047), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-249195) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02610, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06270, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10467, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12535, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12861, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14675, EN.Certificate.DegreeTransfer.P000.m0047), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3737025) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02608, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08308, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13047, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13867, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14675, EN.Certificate.DegreeTransfer.P000.m0047), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14766, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-237871) 33554432, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07648, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (522817) 33554432, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02630, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05644, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07648, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07822, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1676257) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02626, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06382, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14678, EN.Certificate.DegreeTransfer.P000.m0013), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01072
end
