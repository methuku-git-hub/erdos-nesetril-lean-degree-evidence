module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-3166419) 33554432, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00630, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01552, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03544, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03726, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-2783309) 33554432, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00627, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01685, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03044, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03044, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03726, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-3529287) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00624, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02117, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03044, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03153, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03544, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03726, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-3529287) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00624, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02117, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03044, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03153, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03544, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03726, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (68599) 8388608, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01552, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04156, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04400, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08484, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09408, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07362, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1168491) 33554432, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01548, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04279, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04400, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06466, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06466, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09408, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07685, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-3949109) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01544, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05227, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06466, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08344, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08484, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09408, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-3949109) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01544, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05227, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06466, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08344, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08484, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09408, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01541 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1966971) 33554432, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01542, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07162, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07362, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07685, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (156063) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04161, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04406, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08494, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10145, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-4795645) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01567, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04285, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04406, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06473, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06515, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07654, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-4986605) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01563, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05234, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06473, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08494, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-925049) 8388608, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01560, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05311, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06515, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08494, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09413, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10145, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01557 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-496617) 16777216, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01558, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07135, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07654, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10145, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10832, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1928241) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00650, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01593, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01814, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02876, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03403, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03015, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03487, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1847301) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00654, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01588, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01814, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02867, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03403, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03006, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03487, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1313465) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00647, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02055, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02867, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02876, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03403, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1496121) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00645, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02266, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v03006, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03015, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03487, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-814555) 33554432, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01593, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04168, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04412, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05719, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06882, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06929, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07367, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (518307) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01588, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04292, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04412, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06480, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06882, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06929, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07691, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (505173) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01584, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05241, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05719, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06480, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06882, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (375381) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01581, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05332, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06929, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01578 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (654521) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01579, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07168, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07367, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07691, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10502, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10171, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11156, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-17726011) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00670, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01614, EN.Certificate.DegreeTransfer.P002.m0830), (EN.Certificate.SharedKeys.v01826, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02973, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03432, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02918, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03437, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03597, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03753, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (4267193) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00674, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01609, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01826, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02909, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03432, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02964, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03437, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03585, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03753, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-7635841) 16777216, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00665, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02138, EN.Certificate.DegreeTransfer.P002.m0833), (EN.Certificate.SharedKeys.v02964, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v02918, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03437, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03166, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03585, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03597, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03753, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (1514557) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00667, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02134, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02909, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02973, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03432, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03166, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03585, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03597, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03753, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1952459) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01614, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04174, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04418, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05733, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06896, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05759, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06922, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08507, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09432, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07373, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10131, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10818, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10164, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10858, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11388, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-106053) 4194304, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01609, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04297, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04418, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06494, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06896, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06522, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06922, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09251, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09432, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07696, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10509, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10818, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10593, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10858, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11570, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-592061) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01605, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05255, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05733, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06494, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06896, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08378, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08507, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09251, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09432, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09883, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10131, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10509, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10818, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11388, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11570, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (834683) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01602, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05318, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05759, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06522, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06922, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08378, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08507, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09251, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09432, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09953, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10164, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10593, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10858, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11388, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11570, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01599 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (1703571) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01600, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07175, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07373, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07696, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09883, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10131, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10509, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10818, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09953, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10164, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10593, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10858, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11163, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11388, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11570, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-986553) 33554432, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04180, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04425, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08514, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1468055) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01627, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04308, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04425, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07648, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2191831) 33554432, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05339, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08514, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2191831) 33554432, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05339, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08514, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09439, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01620 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2117719) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07129, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07648, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-3005003) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01651, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04191, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04430, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05785, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06954, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08518, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07343, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07968, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10150, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-9083761) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01646, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04301, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04430, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06557, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06571, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06954, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07665, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07968, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10558, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-855077) 33554432, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01642, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05346, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05785, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06557, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06947, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08424, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08518, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09918, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10150, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11189, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-17281883) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01639, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05360, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06571, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06954, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08424, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08518, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09284, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09449, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10558, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11189, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01636 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (836805) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01637, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07142, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07343, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07665, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07968, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09918, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10150, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10551, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10157, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10558, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10851, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11189, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11414, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11588, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-2726189) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00591, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01672, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01782, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03030, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03471, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03612, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1297827) 33554432, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00601, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01530, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01782, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02930, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03471, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2536507) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00588, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02034, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03030, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03092, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03612, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P002.m0834)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-4802853) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00586, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02245, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02930, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03471, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03092, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03612, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-313537) 16777216, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01672, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04198, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04436, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05797, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06993, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08523, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07385, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-862339) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01667, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04272, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04436, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06634, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06993, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07678, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (643917) 33554432, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01663, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05367, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05797, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08438, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08523, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (189699) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01660, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05402, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06634, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06993, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08438, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08523, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01657 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (1852305) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01658, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07189, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07385, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07678, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-4630793) 67108864, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00620, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01689, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01798, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03049, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03049, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03627, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03722, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-851) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00627, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01548, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01798, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02825, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02825, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03537, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03722, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-823735) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00617, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02113, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02825, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03049, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03150, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03537, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03627, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03722, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-823735) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00617, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02113, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02825, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03049, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03150, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03537, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03627, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03722, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1388907) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01689, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04204, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04442, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05802, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05802, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08528, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09475, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07391, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08048, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (507529) 33554432, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01685, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04279, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04442, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06599, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06599, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09325, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09475, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07685, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08048, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11601, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1136293) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01681, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05381, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05802, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06599, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08452, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08528, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09325, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09475, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11601, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (1136293) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01681, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05381, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05802, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06599, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08452, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08528, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09325, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09475, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11601, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01678 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-5632827) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01679, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07196, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07391, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07685, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08048, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11601, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (5540173) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01705, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04318, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04448, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-2383593648022951432313555828675384707) 12144133315005644969679264602004652032, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01701, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04360, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04448, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07822, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (477086217214305265805032417989236551) 12144133315005644969679264602004652032, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01698, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07407, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07822, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11761, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-287937) 4194304, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07438, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11761, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00688
end
