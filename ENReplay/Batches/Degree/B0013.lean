module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01991 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (3238815) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01992, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06044, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12303, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v07240, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12353, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09581, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12573, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-827149) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00071, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00459, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00585, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00585, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00678, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00273, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00525, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00585, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00678, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00273, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00525, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00585, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00678, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2205109) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00448, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02023, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02496, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03263, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03509, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-135169) 8388608, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00460, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00986, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v01658, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01658, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02389, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02496, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03509, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (457529) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00451, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01165, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01658, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02203, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02389, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03263, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03509, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (457529) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00451, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01165, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01658, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02203, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02389, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03263, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03509, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02012 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1805667) 33554432, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02023, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04555, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06201, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09142, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12132, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12327, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v12407, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02012 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1086927) 33554432, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02019, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04846, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06201, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07189, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07189, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v12007, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12132, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07292, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12407, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13135, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02012 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-595613) 33554432, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02015, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05108, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07189, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08596, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09142, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12007, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12132, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12826, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13135, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02012 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-595613) 33554432, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02015, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05108, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07189, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08596, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09142, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12007, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12132, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12826, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13135, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02012 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2698235) 67108864, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02013, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06063, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12327, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v07292, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12407, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P003.m0962), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12826, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v13024, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13135, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-562101) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00582, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02043, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03025, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1739685) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01779, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1334511) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00588, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01663, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01779, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03025, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-336317) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00580, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02242, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02028 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (195059) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02043, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04560, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06459, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12646, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13416, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02028 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (576027) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02038, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05213, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07497, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12646, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13416, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02028 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (372613) 16777216, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02034, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05367, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06459, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07497, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13416, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02028 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-187373) 33554432, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02031, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05821, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02028 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1075303) 33554432, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02029, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08616, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12646, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13416, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-3570389) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00641, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02060, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03399, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03121, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-206737) 4194304, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00647, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01584, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01811, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03399, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03481, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-206737) 4194304, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00647, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01584, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01811, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03399, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03481, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-4581) 65536, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00639, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02263, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03481, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03121, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02049 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1022427) 16777216, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02060, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04566, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v08915, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12378, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02049 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-2210423) 33554432, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02055, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05241, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07510, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08915, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12025, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02049 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2210423) 33554432, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02055, EN.Certificate.DegreeTransfer.P003.m1001), (EN.Certificate.SharedKeys.v05241, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07510, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08915, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12025, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P003.m0982)]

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02049 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1591107) 16777216, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02052, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05828, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12025, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02049 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-7843207) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02050, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08630, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12378, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v09876, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12881, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13465, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02065 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-3975943) 67108864, #[(⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02080, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04571, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06473, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09191, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02065 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-826525) 33554432, #[(⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02075, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05248, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07522, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09191, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P003.m0982)]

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02065 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1509009) 33554432, #[(⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02071, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05374, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06473, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07522, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02065 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1307585) 67108864, #[(⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02068, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05834, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09191, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12149, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02065 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-78727) 2097152, #[(⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02066, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-223351) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00547, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02101, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02810, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02867, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03292, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03212, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-560783) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00563, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01468, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01763, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02810, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03292, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02841, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03308, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-1764791) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00553, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01505, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01763, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02867, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03292, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02883, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03308, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-955281) 16777216, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00545, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02221, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02841, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02883, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03308, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03212, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02086 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-4554217) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02101, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04578, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06431, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06480, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v08935, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12389, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02086 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-2470205) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02096, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05220, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06431, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07479, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08935, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08684, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12036, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09806, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02086 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-258095) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02092, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05283, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06480, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07479, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08935, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12036, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02086 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (74269) 33554432, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02089, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05857, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08684, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12036, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02086 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-407487) 16777216, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02087, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08602, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12389, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09806, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12614, EN.Certificate.DegreeTransfer.P003.m1002), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P003.m0996), (EN.Certificate.SharedKeys.v12922, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13985, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-4632887) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00612, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02122, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02829, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03040, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03540, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03719, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1007847) 16777216, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00624, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01544, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02822, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02829, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03540, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03719, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1449139) 16777216, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00617, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01681, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03040, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03719, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1014603) 16777216, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00614, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02110, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02822, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03540, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03719, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02107 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1182961) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02122, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04584, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06438, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06501, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09197, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12162, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12395, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02107 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (2684821) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02117, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05227, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06438, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07503, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08677, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09197, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12162, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02107 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (2733661) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02113, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05381, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06501, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07503, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12162, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02107 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (2378483) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02110, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05841, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08677, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09197, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12162, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12780, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02107 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (2996305) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02108, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08623, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12395, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12780, EN.Certificate.DegreeTransfer.P003.m1003), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13559, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-15969201) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00660, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02143, EN.Certificate.DegreeTransfer.P002.m0833), (EN.Certificate.SharedKeys.v02968, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v02913, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03428, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03170, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03588, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03592, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03747, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-31037677) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00665, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01605, EN.Certificate.DegreeTransfer.P002.m0830), (EN.Certificate.SharedKeys.v01822, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02961, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03423, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02913, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03428, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03592, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03747, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (1950911) 33554432, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00667, EN.Certificate.DegreeTransfer.P003.m1004), (EN.Certificate.SharedKeys.v01602, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01822, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02906, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03423, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02968, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03428, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03588, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03747, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1290765) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00662, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02131, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02906, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02961, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03423, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03170, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03588, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03592, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03747, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02128 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-3012539) 16777216, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02143, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04590, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06452, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06487, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v08963, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06689, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09210, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09237, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12174, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12401, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12664, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v12696, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13436, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13715, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13748, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02128 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (653063) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02138, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05255, EN.Certificate.DegreeTransfer.P003.m0983), (EN.Certificate.SharedKeys.v06452, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v07515, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08963, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08698, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09210, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v12049, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12174, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09883, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12664, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13436, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13512, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13715, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13999, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02128 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4140177) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02134, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05318, EN.Certificate.DegreeTransfer.P003.m0991), (EN.Certificate.SharedKeys.v06487, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v07515, EN.Certificate.DegreeTransfer.P003.m0984), (EN.Certificate.SharedKeys.v08963, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v08726, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09237, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12049, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12174, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v09953, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12696, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13436, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v13545, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13748, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13999, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02128 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-6526255) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02131, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v05846, EN.Certificate.DegreeTransfer.P003.m0995), (EN.Certificate.SharedKeys.v06689, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v08698, EN.Certificate.DegreeTransfer.P003.m0985), (EN.Certificate.SharedKeys.v09210, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v08726, EN.Certificate.DegreeTransfer.P003.m0992), (EN.Certificate.SharedKeys.v09237, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12049, EN.Certificate.DegreeTransfer.P003.m0986), (EN.Certificate.SharedKeys.v12174, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12785, EN.Certificate.DegreeTransfer.P003.m1005), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13512, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13715, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13545, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13748, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13999, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02128 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1283677) 33554432, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02129, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v08636, EN.Certificate.DegreeTransfer.P003.m0997), (EN.Certificate.SharedKeys.v12401, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v09883, EN.Certificate.DegreeTransfer.P003.m0987), (EN.Certificate.SharedKeys.v12664, EN.Certificate.DegreeTransfer.P003.m0976), (EN.Certificate.SharedKeys.v09953, EN.Certificate.DegreeTransfer.P003.m0993), (EN.Certificate.SharedKeys.v12696, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P003.m0988), (EN.Certificate.SharedKeys.v13436, EN.Certificate.DegreeTransfer.P003.m0978), (EN.Certificate.SharedKeys.v12785, EN.Certificate.DegreeTransfer.P003.m1005), (EN.Certificate.SharedKeys.v12915, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13512, EN.Certificate.DegreeTransfer.P003.m0989), (EN.Certificate.SharedKeys.v13715, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13545, EN.Certificate.DegreeTransfer.P003.m0994), (EN.Certificate.SharedKeys.v13748, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v13999, EN.Certificate.DegreeTransfer.P003.m0990), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02149 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-126277) 33554432, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02160, EN.Certificate.DegreeTransfer.P003.m0966), (EN.Certificate.SharedKeys.v04596, EN.Certificate.DegreeTransfer.P003.m0967), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P003.m0968), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P003.m0969), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P003.m0970), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P003.m0971), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P003.m0972), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P003.m0973), (EN.Certificate.SharedKeys.v12181, EN.Certificate.DegreeTransfer.P003.m0974), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P003.m0975), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0999), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P003.m0977), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P003.m1000), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P003.m0979), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0980), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P003.m0981), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P003.m0982)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00880
end
