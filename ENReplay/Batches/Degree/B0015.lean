module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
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
namespace EN.Certificate.ReplayDegreeRows.Rows00960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1577389) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02298, EN.Certificate.DegreeTransfer.P003.m1057), (EN.Certificate.SharedKeys.v05888, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v08915, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09364, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12240, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1577389) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02298, EN.Certificate.DegreeTransfer.P003.m1057), (EN.Certificate.SharedKeys.v05888, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v08915, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09364, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12240, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-139255) 33554432, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02295, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05912, EN.Certificate.DegreeTransfer.P003.m1059), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12240, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2239337) 16777216, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02293, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v11988, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12476, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2328787) 33554432, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02319, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04652, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12245, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13202, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2966335) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02315, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05895, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12245, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13041, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13202, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-574601) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02311, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05918, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08976, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12245, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-574601) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02311, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05918, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08976, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12245, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-4163645) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02309, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v11953, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13041, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13202, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13846, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14177, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14339, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-2495453) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00700, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02339, EN.Certificate.DegreeTransfer.P003.m1022), (EN.Certificate.SharedKeys.v03296, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03403, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03657, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03771, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-714949) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00709, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02298, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03292, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03296, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03657, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03771, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-660113) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00703, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02330, EN.Certificate.DegreeTransfer.P003.m1012), (EN.Certificate.SharedKeys.v03292, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03403, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03657, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03771, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2847295) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00698, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02407, EN.Certificate.DegreeTransfer.P003.m1056), (EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03771, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-545717) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02339, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04658, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06836, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06882, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09382, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12250, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12486, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (26155) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02334, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05888, EN.Certificate.DegreeTransfer.P003.m1060), (EN.Certificate.SharedKeys.v06836, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v08935, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09382, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12250, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-728691) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02330, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05925, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06882, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08935, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09382, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12250, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13089, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1323295) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02327, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05941, EN.Certificate.DegreeTransfer.P003.m1059), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12250, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (8957) 4194304, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02325, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v11994, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12486, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13034, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13220, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13089, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13874, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2362449) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00719, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02356, EN.Certificate.DegreeTransfer.P003.m1062), (EN.Certificate.SharedKeys.v03416, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03416, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03692, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03330, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P003.m1063), (EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P003.m1064), (EN.Certificate.SharedKeys.v03782, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1108635) 4194304, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00721, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02352, EN.Certificate.DegreeTransfer.P003.m1065), (EN.Certificate.SharedKeys.v03412, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03412, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03689, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03330, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P003.m1063), (EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P003.m1064), (EN.Certificate.SharedKeys.v03782, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (150831) 8388608, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00723, EN.Certificate.DegreeTransfer.P003.m1066), (EN.Certificate.SharedKeys.v02348, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03326, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03412, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03689, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03416, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03692, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P003.m1063), (EN.Certificate.SharedKeys.v03782, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (150831) 8388608, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00723, EN.Certificate.DegreeTransfer.P003.m1066), (EN.Certificate.SharedKeys.v02348, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03326, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03412, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03689, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v03416, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03692, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P003.m1063), (EN.Certificate.SharedKeys.v03782, EN.Certificate.DegreeTransfer.P003.m1017)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-451221) 16777216, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02356, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04664, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06849, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06889, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06889, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09419, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12256, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12492, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13227, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14196, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1039)]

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-2413483) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02352, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05901, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06849, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v08956, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08956, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12168, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12256, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13051, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13227, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14368, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1039)]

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-254981) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02348, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05930, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06889, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08956, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08982, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09419, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12168, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12256, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13094, EN.Certificate.DegreeTransfer.P003.m1067), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13920, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14196, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14368, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1039)]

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-254981) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02348, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05930, EN.Certificate.DegreeTransfer.P003.m1049), (EN.Certificate.SharedKeys.v06889, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v08956, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v08982, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09419, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12168, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12256, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13094, EN.Certificate.DegreeTransfer.P003.m1067), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13920, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14196, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14368, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1039)]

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-986209) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02346, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v12001, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12492, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13051, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13227, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13094, EN.Certificate.DegreeTransfer.P003.m1067), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13094, EN.Certificate.DegreeTransfer.P003.m1068), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13920, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14196, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14368, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1039)]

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1880875) 33554432, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02368, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04669, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12262, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12445, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-947765) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02364, EN.Certificate.DegreeTransfer.P003.m1069), (EN.Certificate.SharedKeys.v05948, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12262, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-947765) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02364, EN.Certificate.DegreeTransfer.P003.m1069), (EN.Certificate.SharedKeys.v05948, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12262, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-947765) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02364, EN.Certificate.DegreeTransfer.P003.m1069), (EN.Certificate.SharedKeys.v05948, EN.Certificate.DegreeTransfer.P003.m1040), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12262, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (558793) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02362, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v11943, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12445, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P003.m1058), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P003.m1051), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14374, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-3226967) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02383, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04678, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09444, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06960, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12266, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12465, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P003.m1039)]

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (2021633) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02378, EN.Certificate.DegreeTransfer.P003.m1057), (EN.Certificate.SharedKeys.v05934, EN.Certificate.DegreeTransfer.P003.m1060), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09008, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09444, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12266, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13952, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (2021633) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02378, EN.Certificate.DegreeTransfer.P003.m1057), (EN.Certificate.SharedKeys.v05934, EN.Certificate.DegreeTransfer.P003.m1060), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09008, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09444, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12266, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13952, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (536153) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02375, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05958, EN.Certificate.DegreeTransfer.P003.m1059), (EN.Certificate.SharedKeys.v06960, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12186, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12266, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13121, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-284467) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02373, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v11959, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12465, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13306, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v13952, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13121, EN.Certificate.DegreeTransfer.P003.m1054), (EN.Certificate.SharedKeys.v13313, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14234, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14383, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-5309689) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00679, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02399, EN.Certificate.DegreeTransfer.P003.m1056), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03645, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-87411) 33554432, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P003.m1066), (EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03277, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03645, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-87411) 33554432, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P003.m1066), (EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03277, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03645, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-3968169) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00681, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02391, EN.Certificate.DegreeTransfer.P003.m1022), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-2658643) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02399, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04684, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09456, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12506, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (543811) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P003.m1057), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P003.m1060), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09028, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09456, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (543811) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P003.m1057), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P003.m1060), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09028, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09456, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-163945) 16777216, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02391, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05964, EN.Certificate.DegreeTransfer.P003.m1059), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13135, EN.Certificate.DegreeTransfer.P003.m1071), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-3017581) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02389, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v12007, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12506, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14025, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13135, EN.Certificate.DegreeTransfer.P003.m1071), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-2004139) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00695, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02415, EN.Certificate.DegreeTransfer.P003.m1056), (EN.Certificate.SharedKeys.v03363, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03453, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03453, EN.Certificate.DegreeTransfer.P003.m1023), (EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03736, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03768, EN.Certificate.DegreeTransfer.P003.m1070)]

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
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1188133) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00707, EN.Certificate.DegreeTransfer.P001.m0480), (EN.Certificate.SharedKeys.v02295, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v03289, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03289, EN.Certificate.DegreeTransfer.P003.m1019), (EN.Certificate.SharedKeys.v03654, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v03363, EN.Certificate.DegreeTransfer.P003.m1020), (EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P003.m1021), (EN.Certificate.SharedKeys.v03768, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1288977) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00698, EN.Certificate.DegreeTransfer.P003.m1055), (EN.Certificate.SharedKeys.v02327, EN.Certificate.DegreeTransfer.P003.m1012), (EN.Certificate.SharedKeys.v03289, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03396, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03654, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v03453, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03736, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03768, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1288977) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00698, EN.Certificate.DegreeTransfer.P003.m1055), (EN.Certificate.SharedKeys.v02327, EN.Certificate.DegreeTransfer.P003.m1012), (EN.Certificate.SharedKeys.v03289, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v03396, EN.Certificate.DegreeTransfer.P003.m1013), (EN.Certificate.SharedKeys.v03654, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v03453, EN.Certificate.DegreeTransfer.P003.m1014), (EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P003.m1015), (EN.Certificate.SharedKeys.v03736, EN.Certificate.DegreeTransfer.P003.m1016), (EN.Certificate.SharedKeys.v03768, EN.Certificate.DegreeTransfer.P003.m1070)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-965451) 33554432, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02415, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v04689, EN.Certificate.DegreeTransfer.P003.m1024), (EN.Certificate.SharedKeys.v06973, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v06986, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v06986, EN.Certificate.DegreeTransfer.P003.m1028), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v09481, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12276, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v12511, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14486, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (397831) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02411, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v05912, EN.Certificate.DegreeTransfer.P003.m1060), (EN.Certificate.SharedKeys.v06973, EN.Certificate.DegreeTransfer.P003.m1025), (EN.Certificate.SharedKeys.v09034, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09034, EN.Certificate.DegreeTransfer.P003.m1042), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P003.m1029), (EN.Certificate.SharedKeys.v12204, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12276, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14394, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14486, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (103187) 16777216, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02407, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05941, EN.Certificate.DegreeTransfer.P003.m1072), (EN.Certificate.SharedKeys.v06986, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09034, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09062, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09481, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12204, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12276, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14394, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14486, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (103187) 16777216, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02407, EN.Certificate.DegreeTransfer.P003.m1048), (EN.Certificate.SharedKeys.v05941, EN.Certificate.DegreeTransfer.P003.m1072), (EN.Certificate.SharedKeys.v06986, EN.Certificate.DegreeTransfer.P003.m1026), (EN.Certificate.SharedKeys.v09034, EN.Certificate.DegreeTransfer.P003.m1041), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P003.m1027), (EN.Certificate.SharedKeys.v09062, EN.Certificate.DegreeTransfer.P003.m1050), (EN.Certificate.SharedKeys.v09481, EN.Certificate.DegreeTransfer.P003.m1030), (EN.Certificate.SharedKeys.v12204, EN.Certificate.DegreeTransfer.P003.m1043), (EN.Certificate.SharedKeys.v12276, EN.Certificate.DegreeTransfer.P003.m1031), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14394, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14486, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-1372055) 16777216, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02405, EN.Certificate.DegreeTransfer.P003.m1018), (EN.Certificate.SharedKeys.v12013, EN.Certificate.DegreeTransfer.P003.m1053), (EN.Certificate.SharedKeys.v12511, EN.Certificate.DegreeTransfer.P003.m1032), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P003.m1044), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P003.m1033), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P003.m1061), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P003.m1034), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m1045), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1035), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P003.m1071), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P003.m1036), (EN.Certificate.SharedKeys.v14031, EN.Certificate.DegreeTransfer.P003.m1046), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P003.m1037), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P003.m1052), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P003.m1038), (EN.Certificate.SharedKeys.v14394, EN.Certificate.DegreeTransfer.P003.m1047), (EN.Certificate.SharedKeys.v14486, EN.Certificate.DegreeTransfer.P003.m1039)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-2094637) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02431, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07297, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12445, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12471, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (299353) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02427, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07297, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12471, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P003.m1089)]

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (563199) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02423, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06162, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12445, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P003.m1089)]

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (563199) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02423, EN.Certificate.DegreeTransfer.P003.m1098), (EN.Certificate.SharedKeys.v06162, EN.Certificate.DegreeTransfer.P003.m1099), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12445, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12830, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-2824191) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02421, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v06189, EN.Certificate.DegreeTransfer.P003.m1103), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12471, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P003.m1101), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P003.m1104), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13288, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14491, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-1579455) 33554432, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02445, EN.Certificate.DegreeTransfer.P003.m1073), (EN.Certificate.SharedKeys.v04858, EN.Certificate.DegreeTransfer.P003.m1074), (EN.Certificate.SharedKeys.v07302, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v07302, EN.Certificate.DegreeTransfer.P003.m1076), (EN.Certificate.SharedKeys.v10058, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P003.m1082), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P003.m1084), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v10145, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-257659) 33554432, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02440, EN.Certificate.DegreeTransfer.P003.m1105), (EN.Certificate.SharedKeys.v06087, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07302, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09619, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10058, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-257659) 33554432, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02440, EN.Certificate.DegreeTransfer.P003.m1105), (EN.Certificate.SharedKeys.v06087, EN.Certificate.DegreeTransfer.P003.m1090), (EN.Certificate.SharedKeys.v07302, EN.Certificate.DegreeTransfer.P003.m1075), (EN.Certificate.SharedKeys.v09619, EN.Certificate.DegreeTransfer.P003.m1091), (EN.Certificate.SharedKeys.v10058, EN.Certificate.DegreeTransfer.P003.m1077), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P003.m1094), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1083), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P003.m1095), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1085), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-3031253) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02437, EN.Certificate.DegreeTransfer.P003.m1105), (EN.Certificate.SharedKeys.v06175, EN.Certificate.DegreeTransfer.P003.m1106), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P003.m1078), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P003.m1092), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P003.m1079), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P003.m1100), (EN.Certificate.SharedKeys.v12450, EN.Certificate.DegreeTransfer.P003.m1080), (EN.Certificate.SharedKeys.v12836, EN.Certificate.DegreeTransfer.P003.m1093), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P003.m1081), (EN.Certificate.SharedKeys.v09673, EN.Certificate.DegreeTransfer.P003.m1104), (EN.Certificate.SharedKeys.v10145, EN.Certificate.DegreeTransfer.P003.m1086), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m1096), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1087), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m1102), (EN.Certificate.SharedKeys.v13246, EN.Certificate.DegreeTransfer.P003.m1088), (EN.Certificate.SharedKeys.v14497, EN.Certificate.DegreeTransfer.P003.m1097), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P003.m1089)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows01008
end
